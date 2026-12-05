"""Independent integer replay of the two bounds excluding the k=1 stock profile."""

from fractions import Fraction
import json
from math import comb


def main():
    signer, verifier = 10_000_000, 450
    # For e<=29 the number of possible sequences is at most C(l+28,29).
    # At l>=128 its ratio on increasing l once is (l+29)/l <= 2,
    # while the lower bound 2^l on the volume doubles. Below 128 the
    # denominator bound is fixed at 2^128 and the numerator is increasing.
    low_deficit_bound = signer * comb(156, 29)
    assert low_deficit_bound < 2**128
    cells = 0
    lengths = 0
    closest = Fraction(0)
    where = None
    for layers in range(1, 11):
        for layer_height in range(24):
            height = layers * layer_height
            if height < 106:
                continue
            max_deficit = (verifier - 2 - height) // layers - 2
            if max_deficit <= 29:
                continue
            cells += 1
            min_forest_cost = 1 + 2 * 2**max(0, 128-height)
            layer_budget = max(0, signer-min_forest_cost) // layers
            max_length = (layer_budget+1) // 2**layer_height // 2
            for length in range(1, max_length+1):
                lengths += 1
                binary_tree = 2**layer_height * (2*length+2) - 1
                max_trials = max(0, layer_budget-binary_tree)
                card_bound = comb(length+max_deficit-1, max_deficit)
                ratio = Fraction(max_trials*card_bound, max(2**128,2**length))
                if ratio > closest:
                    closest = ratio
                    where = [layers, layer_height, length, max_deficit]
                if ratio >= 1:
                    raise ValueError(f"Unresolved tuple: {layers, layer_height, length, max_deficit}")
    print(json.dumps({
        "result":"pass", "queries":"any positive integer", "scope":"no byte cap",
        "fixed_sum_bound_at_length_128_times_signer_budget":low_deficit_bound,
        "threshold_word_count":2**128, "higher_deficit_layer_pairs":cells,
        "higher_deficit_positive_lengths":lengths, "closest_upper_ratio":str(closest),
        "closest_layers_height_length_deficit":where,
    }, indent=2))


if __name__ == "__main__":
    main()
