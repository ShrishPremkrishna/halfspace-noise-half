import Third.Probability
import Controls

namespace ThirdChallenge
theorem verifiedBound : quantitative := fun _ a s b hb => Third.affine_bound a s b hb
theorem verified : affine (1/3) := Third.affine
theorem verifiedStrict : strictHomogeneous := Third.homogeneous
#print axioms verifiedBound
#print axioms verified
#print axioms Third.change_bound
#print axioms Third.matching_rate
#print axioms verifiedStrict
#print axioms Third.affine_bound
#print axioms Third.gaussian
end ThirdChallenge
