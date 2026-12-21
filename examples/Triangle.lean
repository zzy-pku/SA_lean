import Std

/- CLEVER 第 45 题的最小示例。保留参考规格 (8348039a) 和修订提案
   (de60d673) 的逻辑分组，直接传入底 a、高 h 和候选面积 r。
   原题与核验记录见 docs/课程项目报告.md §4.3。 -/
namespace Triangle

def original (a h r : Rat) : Prop :=
  a = 0 → r = 0 ∧ (a ≠ 0 → (2 * r) / a = h)

def corrected (a h r : Rat) : Prop :=
  (a = 0 → r = 0) ∧ (a ≠ 0 → (2 * r) / a = h)

-- 原条件：无论底和高是多少，返回 0 都能通过。
theorem zeroAlwaysPasses (a h : Rat) : original a h 0 := by
  intro ha
  exact ⟨rfl, fun hne => False.elim (hne ha)⟩

-- 修订后，底为 5、高为 3 时，拒绝 0，接受 7.5。
example : ¬ corrected 5 3 0 := by
  unfold corrected
  decide +kernel
example : corrected 5 3 (15 / 2) := by
  unfold corrected
  decide +kernel

end Triangle
