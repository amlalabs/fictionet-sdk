module

public import Aeneas

public section

/-!
A bulk slice store agrees with scalar stores to the same consecutive
positions. The Aeneas lemmas `List.map_setSlice!` and `List.length_setSlice!`
commute byte interpretation with the store and preserve buffer length.
-/

namespace JsonProtoSpec.Base64

/-- A store of zero bytes leaves the buffer unchanged. -/
@[simp] theorem setSlice!_nil (output : List α) (position : Nat) :
    output.setSlice! position [] = output := by
  simp [List.setSlice!]

/-- Store the first byte with an indexed write, then store the remaining
bytes from the next position. Both sides clip to the destination length. -/
theorem setSlice!_cons (output : List α) (position : Nat) (byte : α) (rest : List α) :
    output.setSlice! position (byte :: rest) =
      (output.set position byte).setSlice! (position + 1) rest := by
  apply List.ext_getElem?
  intro i
  by_cases inside : i < output.length
  · by_cases before : i < position
    · rw [List.setSlice!_getElem?_prefix _ _ _ _ before,
        List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
        List.getElem?_set_ne (by omega)]
    · by_cases current : i = position
      · subst i
        rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp, inside⟩,
          List.setSlice!_getElem?_prefix _ _ _ _ (by omega),
          List.getElem?_set_self inside]
        simp
      · by_cases covered : i < position + 1 + rest.length
        · have advanced : i - position = i - (position + 1) + 1 := by omega
          rw [List.setSlice!_getElem?_middle _ _ _ _ ⟨by omega, by simp; omega, inside⟩,
            List.setSlice!_getElem?_middle _ _ _ _
              ⟨by omega, by omega, by simpa only [List.length_set] using inside⟩,
            advanced, List.getElem?_cons_succ]
        · rw [List.setSlice!_getElem?_suffix _ _ _ _ (by simp; omega),
            List.setSlice!_getElem?_suffix _ _ _ _ (by omega),
            List.getElem?_set_ne (by omega)]
  · have beyond := Nat.le_of_not_gt inside
    have leftBeyond : (output.setSlice! position (byte :: rest)).length ≤ i := by
      simpa only [List.length_setSlice!] using beyond
    have rightBeyond : ((output.set position byte).setSlice! (position + 1) rest).length ≤ i := by
      simpa only [List.length_setSlice!, List.length_set] using beyond
    rw [List.getElem?_eq_none leftBeyond, List.getElem?_eq_none rightBeyond]

@[expose] def writeOctets (output : List Nat) (position : Nat) : List Nat → List Nat
  | [] => output
  | byte :: rest => writeOctets (output.set position byte) (position + 1) rest

/-- A contiguous byte store has the effect of the same ordered scalar writes. -/
theorem writeOctets_setSlice (output : List Nat) (position : Nat) (bytes : List Nat) :
    writeOctets output position bytes = output.setSlice! position bytes := by
  induction bytes generalizing output position with
  | nil => simp [writeOctets]
  | cons byte tail ih => rw [writeOctets, ih, setSlice!_cons]

/-- Writing concatenated octets equals writing each list at its consecutive offset. -/
theorem writeOctets_append (output : List Nat) (position : Nat) (first rest : List Nat) :
    writeOctets output position (first ++ rest) =
      writeOctets (writeOctets output position first) (position + first.length) rest := by
  induction first generalizing output position with
  | nil => simp [writeOctets]
  | cons byte first ih =>
    simp only [List.cons_append, writeOctets, List.length_cons, ih]
    congr 1
    omega

end JsonProtoSpec.Base64
