#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint32_t;
using Capacity = std::uint64_t;
using Count = __uint128_t;

static std::string decimal(Count value) {
    std::string digits;
    do {
        digits.push_back(static_cast<char>('0' + static_cast<int>(value % 10)));
        value /= 10;
    } while (value);
    std::reverse(digits.begin(), digits.end());
    return digits;
}

static Mask reverse(Mask bits, int width) {
    bits = ((bits & 0x55555555U) << 1) | ((bits >> 1) & 0x55555555U);
    bits = ((bits & 0x33333333U) << 2) | ((bits >> 2) & 0x33333333U);
    bits = ((bits & 0x0f0f0f0fU) << 4) | ((bits >> 4) & 0x0f0f0f0fU);
    bits = ((bits & 0x00ff00ffU) << 8) | ((bits >> 8) & 0x00ff00ffU);
    bits = (bits << 16) | (bits >> 16);
    return width == 0 ? 0 : bits >> (32 - width);
}

struct Orbit {
    Mask cuts;
    Capacity factorial_product;
    Capacity orders;
};

static std::vector<Orbit> orbits(int n, int blocks, const std::vector<Capacity>& factorial) {
    std::vector<Orbit> result;
    const Mask limit = Mask{1} << (n - 1);
    Mask cuts = (Mask{1} << (blocks - 1)) - 1;
    while (cuts < limit) {
        const Mask reversed = reverse(cuts, n - 1);
        if (cuts <= reversed) {
            Capacity product = 1;
            int previous = 0;
            for (Mask remaining = cuts; remaining; remaining &= remaining - 1) {
                const int cut = std::countr_zero(remaining) + 1;
                product *= factorial[cut - previous];
                previous = cut;
            }
            product *= factorial[n - previous];
            result.push_back({cuts, product, cuts == reversed ? 1U : 2U});
        }
        if (cuts == 0) break;
        const Mask low = cuts & (0U - cuts);
        const Mask raised = cuts + low;
        cuts = raised | (((raised ^ cuts) >> 2) / low);
    }
    return result;
}

class Flow {
    struct Edge { int to, next; Capacity residual; };
    std::vector<Edge> edges;
    std::vector<int> head, distance, cursor, queue;

    bool levels(int source, int sink) {
        std::fill(distance.begin(), distance.end(), -1);
        queue.clear();
        queue.push_back(source);
        distance[source] = 0;
        for (std::size_t i = 0; i < queue.size(); ++i) {
            const int from = queue[i];
            if (distance[sink] >= 0 && distance[from] >= distance[sink]) break;
            for (int e = head[from]; e >= 0; e = edges[e].next) {
                const Edge& arc = edges[e];
                if (arc.residual && distance[arc.to] < 0) {
                    distance[arc.to] = distance[from] + 1;
                    queue.push_back(arc.to);
                }
            }
        }
        return distance[sink] >= 0;
    }

    Capacity send(int from, int sink, Capacity available) {
        if (from == sink) return available;
        Capacity sent = 0;
        for (int& e = cursor[from]; e >= 0; e = edges[e].next) {
            Edge& arc = edges[e];
            if (!arc.residual || distance[arc.to] != distance[from] + 1) continue;
            const Capacity step = send(arc.to, sink, std::min(available - sent, arc.residual));
            arc.residual -= step;
            edges[e ^ 1].residual += step;
            sent += step;
            if (sent == available) break;
        }
        if (sent == 0) distance[from] = -1;
        return sent;
    }

public:
    Flow(int vertices, std::size_t arcs)
        : head(vertices, -1), distance(vertices), cursor(vertices) {
        edges.reserve(2 * arcs);
        queue.reserve(vertices);
    }

    void add(int from, int to, Capacity capacity) {
        const int index = static_cast<int>(edges.size());
        edges.push_back({to, head[from], capacity});
        edges.push_back({from, head[to], 0});
        head[from] = index;
        head[to] = index + 1;
    }

    Capacity max_flow(int source, int sink, Capacity target) {
        Capacity total = 0;
        while (total < target && levels(source, sink)) {
            cursor = head;
            total += send(source, sink, target - total);
        }
        return total;
    }

    void verify(int source, int sink, Capacity value, Capacity edge_capacity,
                const std::vector<Capacity>& terminal_capacity) const {
        std::vector<__int128_t> balance(head.size());
        for (int from = 0; from <= sink; ++from) {
            for (int e = head[from]; e >= 0; e = edges[e].next) {
                if (e % 2 != 0) continue;
                const Edge& arc = edges[e];
                const Capacity initial = from == source ? terminal_capacity[arc.to]
                    : arc.to == sink ? terminal_capacity[from] : edge_capacity;
                const Capacity used = edges[e ^ 1].residual;
                if (used > initial || initial - used != arc.residual)
                    throw std::logic_error("flow exceeds capacity");
                balance[from] -= used;
                balance[arc.to] += used;
            }
        }
        for (int i = 0; i <= sink; ++i) {
            const __int128_t expected = i == source ? -__int128_t(value)
                : i == sink ? __int128_t(value) : 0;
            if (balance[i] != expected) throw std::logic_error("flow is not conserved");
        }
    }
};

static bool hall(int n, int coarse_blocks) {
    const int fine_blocks = coarse_blocks + 1;
    const int largest_block = n - coarse_blocks + 1;
    std::vector<Capacity> small_factorial(largest_block + 1, 1);
    for (int i = 2; i <= largest_block; ++i) {
        if (small_factorial[i - 1] > std::numeric_limits<Capacity>::max() / i)
            throw std::overflow_error("block factorial does not fit");
        small_factorial[i] = small_factorial[i - 1] * i;
    }
    const auto coarse = orbits(n, coarse_blocks, small_factorial);
    const auto fine = orbits(n, fine_blocks, small_factorial);

    Capacity scale = 1;
    for (const auto* rank : {&coarse, &fine}) {
        for (const Orbit& orbit : *rank) {
            const Capacity factor = orbit.factorial_product / std::gcd(scale, orbit.factorial_product);
            if (scale > std::numeric_limits<Capacity>::max() / factor)
                throw std::overflow_error("common denominator does not fit");
            scale *= factor;
        }
    }

    const auto capacity = [scale](const Orbit& orbit) -> Capacity {
        const Count value = Count(orbit.orders) * (scale / orbit.factorial_product);
        if (value > std::numeric_limits<Capacity>::max()) throw std::overflow_error("capacity does not fit");
        return static_cast<Capacity>(value);
    };
    const auto sum_capacities = [&](const auto& orbits) -> Capacity {
        Count sum = 0;
        for (const Orbit& orbit : orbits) sum += capacity(orbit);
        if (sum > std::numeric_limits<Capacity>::max()) throw std::overflow_error("rank capacity does not fit");
        return static_cast<Capacity>(sum);
    };
    const Capacity left = sum_capacities(coarse);
    const Capacity right = sum_capacities(fine);

    // Independently count both full ranks using the Stirling recurrence.
    std::vector<Count> ranks(n + 1, 0);
    ranks[0] = 1;
    Count factorial = 1;
    for (int i = 1; i <= n; ++i) {
        factorial *= i;
        for (int j = i; j > 0; --j) ranks[j] = j * (ranks[j] + ranks[j - 1]);
        ranks[0] = 0;
    }
    if (factorial % scale != 0 || Count(left) * (factorial / scale) != ranks[coarse_blocks] ||
        Count(right) * (factorial / scale) != ranks[fine_blocks])
        throw std::logic_error("orbit counts disagree with the Stirling recurrence");

    const int source = static_cast<int>(coarse.size() + fine.size());
    const int sink = source + 1;
    const Capacity target = std::min(left, right);
    const bool coarse_is_smaller = left <= right;
    std::vector<int> coarse_index(Mask{1} << (n - 1), -1);
    std::vector<Capacity> terminal_capacity(source);
    Flow flow(sink + 1, source + fine.size() * coarse_blocks);

    for (std::size_t i = 0; i < coarse.size(); ++i) {
        coarse_index[coarse[i].cuts] = static_cast<int>(i);
        terminal_capacity[i] = capacity(coarse[i]);
        if (coarse_is_smaller) flow.add(source, static_cast<int>(i), terminal_capacity[i]);
        else flow.add(static_cast<int>(i), sink, terminal_capacity[i]);
    }
    for (std::size_t i = 0; i < fine.size(); ++i) {
        const int fine_vertex = static_cast<int>(coarse.size() + i);
        terminal_capacity[fine_vertex] = capacity(fine[i]);
        if (coarse_is_smaller) flow.add(fine_vertex, sink, terminal_capacity[fine_vertex]);
        else flow.add(source, fine_vertex, terminal_capacity[fine_vertex]);
        Mask cuts = fine[i].cuts;
        for (Mask bits = cuts; bits; bits &= bits - 1) {
            const Mask merged = cuts ^ (bits & (0U - bits));
            const int coarse_vertex = coarse_index[std::min(merged, reverse(merged, n - 1))];
            if (coarse_vertex < 0) throw std::logic_error("missing coarser composition");
            if (coarse_is_smaller) flow.add(coarse_vertex, fine_vertex, target);
            else flow.add(fine_vertex, coarse_vertex, target);
        }
    }
    std::cout << "n=" << n << " ranks=" << coarse_blocks << ',' << fine_blocks
              << " orbits=" << coarse.size() << ',' << fine.size()
              << " rank_sizes=" << decimal(ranks[coarse_blocks]) << ',' << decimal(ranks[fine_blocks])
              << " scale=" << scale << " target=" << target << std::flush;
    const Capacity result = flow.max_flow(source, sink, target);
    flow.verify(source, sink, result, target, terminal_capacity);
    std::cout << " flow=" << result << '\n' << std::flush;
    return result == target;
}

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) {
        std::cerr << "Usage: ordered_partition_flow n [coarser rank j]\n";
        return 2;
    }
    try {
        const int n = std::stoi(argv[1]);
        if (n < 2 || n > 30) throw std::out_of_range("n must be between 2 and 30");
        if (argc == 3) {
            const int j = std::stoi(argv[2]);
            if (j < 1 || j >= n) throw std::out_of_range("j must be between 1 and n-1");
            return hall(n, j) ? 0 : 1;
        }
        bool success = true;
        for (int j = 1; j < n; ++j)
            if (28 * n - 36 < 39 * j && 18 * j < 13 * n + 5)
                success = hall(n, j) && success;
        return success ? 0 : 1;
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << '\n';
        return 2;
    }
}
