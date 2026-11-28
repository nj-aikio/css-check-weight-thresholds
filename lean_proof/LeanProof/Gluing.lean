import LeanProof.Phase

namespace LeanProof.Gluing
open LeanProof.Phase
variable {ι : Type}

/-- Row span over the binary field. -/
inductive Span (rows : Word ι → Prop) : Word ι → Prop
  | zero : Span rows zero
  | generator {x} : rows x → Span rows x
  | add {x y} : Span rows x → Span rows y → Span rows (add x y)

def cut (B x : Word ι) : Word ι := fun j => B j && x j

/-- A coordinate block either contains the support of a generator or misses it. -/
def Isolated (rows : Word ι → Prop) (B : Word ι) : Prop :=
  ∀ r, rows r → cut B r = r ∨ cut B r = zero

private theorem cut_add (B x y : Word ι) :
    cut B (add x y) = add (cut B x) (cut B y) := by
  funext j
  cases h : B j <;> simp [cut, add, h]

theorem cut_mem {rows : Word ι → Prop} {B x : Word ι}
    (hB : Isolated rows B) (hx : Span rows x) : Span rows (cut B x) := by
  induction hx with
  | zero =>
    have hz : cut B zero = zero := by funext j; simp [cut, zero]
    rw [hz]
    exact .zero
  | @generator x hx =>
    rcases hB x hx with h | h
    · rw [h]; exact .generator hx
    · rw [h]; exact .zero
  | add _ _ ih jh =>
    rw [cut_add]
    exact .add ih jh

/-- If each coordinate is covered by an isolated block on which a word agrees
with a stabilizer, one stabilizer realizes all those coordinates at once. -/
theorem pin_on_list (rows : Word ι → Prop) (x : Word ι) (coords : List ι)
    (localPin : ∀ j ∈ coords, ∃ B s : Word ι,
      B j = true ∧ Isolated rows B ∧ Span rows s ∧
      ∀ k, B k = true → s k = x k) :
    ∃ s, Span rows s ∧ ∀ j ∈ coords, s j = x j := by
  induction coords with
  | nil => exact ⟨zero, .zero, by simp⟩
  | cons j js ih =>
    obtain ⟨old, hold, agree⟩ := ih (fun k hk => localPin k (by simp [hk]))
    obtain ⟨B, s, hj, isolated, hs, hsx⟩ := localPin j (by simp)
    let newWord := add old (cut B (add old s))
    refine ⟨newWord, .add hold (cut_mem isolated (.add hold hs)), ?_⟩
    intro k hk
    by_cases inB : B k = true
    · have eq := hsx k inB
      cases ho : old k <;> cases hsk : s k <;> simp_all [newWord, cut, add]
    · have ne : k ≠ j := fun h => inB (h ▸ hj)
      have inTail : k ∈ js := (List.mem_cons.mp hk).resolve_left ne
      have off : B k = false := by cases h : B k <;> simp_all
      simpa [newWord, add, cut, off] using agree k inTail

theorem global_pinning (rows : Word ι → Prop) (x : Word ι) (coords : List ι)
    (cover : ∀ j, j ∈ coords)
    (localPin : ∀ j, ∃ B s : Word ι,
      B j = true ∧ Isolated rows B ∧ Span rows s ∧
      ∀ k, B k = true → s k = x k) : Span rows x := by
  obtain ⟨s, hs, eq⟩ := pin_on_list rows x coords (fun j _ => localPin j)
  have : s = x := funext fun j => eq j (cover j)
  exact this ▸ hs

end LeanProof.Gluing
