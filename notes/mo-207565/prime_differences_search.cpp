#include <gmpxx.h>

#include <algorithm>
#include <iostream>
#include <vector>

int main() {
    constexpr int count = 32771;
    constexpr int bound = 450000;
    std::vector<bool> is_prime(bound, true);
    is_prime[0] = is_prime[1] = false;
    for (int n = 2; n * n < bound; ++n) {
        if (is_prime[n]) {
            for (int multiple = n * n; multiple < bound; multiple += n) {
                is_prime[multiple] = false;
            }
        }
    }

    std::vector<mpz_class> values;
    values.reserve(count);
    for (int n = 2; n < bound && values.size() < count; ++n) {
        if (is_prime[n]) {
            values.emplace_back(n);
        }
    }
    if (values.size() != count) {
        std::cerr << "Sieve bound too small\n";
        return 1;
    }

    int last_positive = 0;
    int positive_count = 0;
    int max_gap = 0;
    for (int k = 1; k < count; ++k) {
        // Update in increasing j so the entry at j + 1 is still from order k - 1.
        for (int j = 0; j < count - k; ++j) {
            mpz_sub(values[j].get_mpz_t(), values[j + 1].get_mpz_t(), values[j].get_mpz_t());
        }
        if (values[0] > 0) {
            if (last_positive != 0) {
                max_gap = std::max(max_gap, k - last_positive);
            }
            last_positive = k;
            ++positive_count;
        } else if (last_positive != 0 && k - last_positive == 3) {
            std::cout << "Counterexample at order " << last_positive << '\n';
            return 2;
        }
        if (k % 4096 == 0) {
            std::cerr << "Computed through order " << k << '\n';
        }
    }
    std::cout << "Last computed order " << count - 1 << '\n'
              << "Checked all start orders 1 through " << count - 4 << '\n'
              << "Positive orders " << positive_count << '\n'
              << "Last positive order " << last_positive << '\n'
              << "Largest gap between successive positive orders " << max_gap << '\n';
}
