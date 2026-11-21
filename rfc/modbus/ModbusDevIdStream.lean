import ModbusServerWitness

set_option autoImplicit false

/-!
# Read Device Identification streams end ([APP] 6.21)

[APP] 6.21: "In case of a response that does not fit into a single
response, several transactions (request/response) must be done. ... For
the following transactions, the client must set the Object Id to the value
returned by the server in its previous response." The promise is that the
transactions end. `devId_progress`: a response with More Follows leaves
strictly fewer objects to return from its Next Object Id. `devId_stream_ends`:
every sequence of responses the rules allow, each request continuing at the
previous Next Object Id, has a last response (More Follows 00) within as
many transactions as the first request has objects to return.
`twoPageStream` is a device whose stream takes two transactions: the
premises can hold.
-/

namespace Modbus.Witness

open Modbus

theorem dropWhile_at {α : Type} (f : α → Nat) : ∀ (L : List α) (i : Nat) (hi : i < L.length),
    (L.map f).Nodup → L.dropWhile (fun o => f o != f L[i]) = L.drop i
  | [], i, hi, _ => by simp at hi
  | x :: L, 0, _, _ => by simp
  | x :: L, i + 1, hi, hnd => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnx, hnd'⟩ := hnd
    simp only [List.length_cons] at hi
    have hi' : i < L.length := by omega
    have hx : f x ≠ f L[i] := by
      intro he
      exact hnx (he ▸ List.mem_map_of_mem (List.getElem_mem hi'))
    rw [List.dropWhile_cons]
    simp only [List.getElem_cons_succ, bne_iff_ne, ne_eq, hx, not_false_eq_true, ↓reduceIte,
      List.drop_succ_cons]
    exact dropWhile_at f L i hi' hnd'

theorem dropWhile_eq_drop {α : Type} (p : α → Bool) : ∀ L : List α, ∃ j, L.dropWhile p = L.drop j
  | [] => ⟨0, by simp⟩
  | x :: L => by
    by_cases hx : p x = true
    · obtain ⟨j, hj⟩ := dropWhile_eq_drop p L
      exact ⟨j + 1, by simp [hx, hj]⟩
    · exact ⟨0, by simp [hx]⟩

/-- Where a stream request for `obj` starts ([APP] 6.21: an unknown object
restarts at zero). -/
def streamStart (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : Nat :=
  if objCategory obj ≤ min code.level m.conformity.level ∧ (m.deviceObjects obj).isSome then obj else 0

/-- The objects a stream request for `obj` still has to return. -/
def remaining (m : DataModel) (code : ReadDevIdCode) (obj : Nat) : Nat :=
  (streamObjects m (min code.level m.conformity.level) (streamStart m code obj)).length

theorem devId_progress (m : DataModel) (code : ReadDevIdCode) (obj : Nat) (r : DevIdResponse)
    (hw : m.WellFormed) (hc : code ≠ .specific) (h : DevIdExecutes m code obj r)
    (hm : r.moreFollows = true) : remaining m code r.nextObjectId < remaining m code obj := by
  have hex : ∃ k, k ≤ (streamObjects m (min code.level m.conformity.level) (streamStart m code obj)).length ∧
      ((streamObjects m (min code.level m.conformity.level) (streamStart m code obj)) ≠ [] → 1 ≤ k) ∧
      r = { code := code, conformity := m.conformity.toNat,
            moreFollows := decide (k < (streamObjects m (min code.level m.conformity.level)
              (streamStart m code obj)).length),
            nextObjectId := if k < (streamObjects m (min code.level m.conformity.level)
              (streamStart m code obj)).length then
              (((streamObjects m (min code.level m.conformity.level) (streamStart m code obj))[k]?).map
                Prod.fst).getD 0 else 0,
            objects := (streamObjects m (min code.level m.conformity.level) (streamStart m code obj)).take k } := by
    cases code
    case specific => exact absurd rfl hc
    all_goals
      obtain ⟨k, hk, -, -, hne, hr⟩ := h
      exact ⟨k, hk, hne, hr⟩
  obtain ⟨k, hk, hne, hr⟩ := hex
  generalize heff : min code.level m.conformity.level = eff at hk hne hr
  unfold remaining
  rw [heff]
  generalize hall : streamObjects m eff (streamStart m code obj) = all at hk hne hr
  subst hr
  simp only [decide_eq_true_eq] at hm
  have hk1 : 1 ≤ k := hne (by intro he; rw [he] at hm; simp at hm)
  simp only [hm, ↓reduceIte, List.getElem?_eq_getElem hm, Option.map_some, Option.getD_some]
  -- `all` is a suffix of the device's objects of the level
  have hallEq : all = (levelObjects m eff).dropWhile (fun o => o.1 != streamStart m code obj) := by
    rw [← hall, streamObjects_eq]
  obtain ⟨j, hj⟩ := dropWhile_eq_drop (fun o : Nat × Bytes => o.1 != streamStart m code obj) (levelObjects m eff)
  rw [hj] at hallEq
  subst hallEq
  simp only [List.length_drop] at hm ⊢
  have hjk : j + k < (levelObjects m eff).length := by omega
  have hget : (List.drop j (levelObjects m eff))[k]'(by simp; omega) = (levelObjects m eff)[j + k] := by
    simp [List.getElem_drop]
  rw [hget]
  have hmem := mem_levelObjects.1 (List.getElem_mem hjk)
  have hstart : streamStart m code (levelObjects m eff)[j + k].1 = (levelObjects m eff)[j + k].1 := by
    unfold streamStart
    simp only [heff, hmem.2.1, hmem.2.2, Option.isSome_some, and_self, ↓reduceIte]
  rw [streamObjects_eq, hstart, dropWhile_at Prod.fst _ _ hjk (levelObjects_nodup m eff hw.objectOrderDistinct)]
  simp only [List.length_drop]
  omega

/-- Every stream of normal responses, each request continuing at the
previous response's Next Object Id, ends: some response has More Follows
00, within as many transactions as the first request has objects to
return ([APP] 6.21). -/
theorem devId_stream_ends (m : DataModel) (code : ReadDevIdCode) (hw : m.WellFormed)
    (hc : code ≠ .specific) (obj : ℕ → Nat) (r : ℕ → DevIdResponse)
    (h : ∀ n, DevIdExecutes m code (obj n) (r n))
    (hnext : ∀ n, (r n).moreFollows = true → obj (n + 1) = (r n).nextObjectId) :
    ∃ n, n ≤ remaining m code (obj 0) ∧ (r n).moreFollows = false := by
  by_contra hne
  have hall : ∀ n, n ≤ remaining m code (obj 0) → (r n).moreFollows = true := by
    intro n hn
    by_contra hf
    exact hne ⟨n, hn, by simpa using hf⟩
  have hdec : ∀ n, n ≤ remaining m code (obj 0) + 1 → remaining m code (obj n) + n ≤ remaining m code (obj 0) := by
    intro n
    induction n with
    | zero => intro _; omega
    | succ n ih =>
      intro hn
      have hm := hall n (by omega)
      have hp := devId_progress m code (obj n) (r n) hw hc (h n) hm
      rw [← hnext n hm] at hp
      have := ih (by omega)
      omega
  have := hdec (remaining m code (obj 0) + 1) le_rfl
  omega

set_option maxRecDepth 100000

/-- A device with three basic identification objects of 100 bytes each:
they do not fit one response. -/
def bigObjects : DataModel :=
  { demoData with
    deviceObjects := fun i =>
      if i = 0 then some (List.replicate 100 0x41) else if i = 1 then some (List.replicate 100 0x42)
      else if i = 2 then some (List.replicate 100 0x43) else none }

theorem bigObjects_wf : bigObjects.WellFormed where
  inputRegs := demoData_wf.inputRegs
  holdingRegs := demoData_wf.holdingRegs
  fileRegs := demoData_wf.fileRegs
  fileRange := demoData_wf.fileRange
  fifoRegs := demoData_wf.fifoRegs
  serverId := demoData_wf.serverId
  serverIdSize := demoData_wf.serverIdSize
  objectIds := by
    intro i h; simp only [bigObjects] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  ascii := by
    intro i v _ h; simp only [bigObjects] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  objectSize := by
    intro i v h; simp only [bigObjects] at h
    split at h
    · cases h; decide
    · split at h
      · cases h; decide
      · split at h
        · cases h; decide
        · cases h
  conformityLevel := demoData_wf.conformityLevel
  objectLevel := by
    intro i h; simp only [bigObjects] at h
    split at h
    · subst_vars; decide
    · split at h
      · subst_vars; decide
      · split at h
        · subst_vars; decide
        · simp at h
  objectOrderDistinct := demoData_wf.objectOrderDistinct
  objectOrderStart := demoData_wf.objectOrderStart
  objectOrderComplete := by
    intro i h; simp only [bigObjects] at h
    simp only [bigObjects, demoData, List.mem_range]
    split at h
    · omega
    · split at h
      · omega
      · split at h
        · omega
        · simp at h

/-- The stream of this device takes two transactions: objects 0 and 1,
then object 2 ([APP] 6.21). Both responses are ones the rules allow. -/
theorem twoPageStream :
    DevIdExecutes bigObjects .basic 0 (devIdReply bigObjects .basic 0) ∧
      (devIdReply bigObjects .basic 0).moreFollows = true ∧
      (devIdReply bigObjects .basic 0).nextObjectId = 2 ∧
      DevIdExecutes bigObjects .basic 2 (devIdReply bigObjects .basic 2) ∧
      (devIdReply bigObjects .basic 2).moreFollows = false :=
  ⟨devIdReply_executes _ _ _ bigObjects_wf trivial, by decide, by decide,
    devIdReply_executes _ _ _ bigObjects_wf trivial, by decide⟩

#print axioms devId_stream_ends
#print axioms twoPageStream

end Modbus.Witness
