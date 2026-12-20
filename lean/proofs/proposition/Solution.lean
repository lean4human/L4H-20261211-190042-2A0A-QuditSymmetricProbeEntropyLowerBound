import Target
import EntropyTheorem

/-- The entropy bound for the fixed symmetric probe in Conjecture 4.8 of
    Schoute, Grinko, Subaşı and Volkoff, arXiv:2411.03648v2. -/
theorem wishpool_solution : wishpool_target_prop :=
  fun d hd => ReflectionEntropy.named_entropy_of_blockCharpoly d hd
    (fun n => ReflectionEntropy.exact_frozen_blockCharpoly d n hd)
