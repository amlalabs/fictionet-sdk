import SshEndEngine

/-! # The control engine's adapter calls, computed

The example engine's identification reader decides the sender rules by
classical choice, and its packet reader takes the longest reading by
classical choice, so neither runs in the kernel. Here:
* `identifyC` computes the identification reader with the test `identOk`,
  and `identifyC_eq` proves it equal to `ctl.identify`;
* `readOk` tests that the octets after the identification line are exactly
  a sender's octets for a list of payloads under key exchange outputs that
  the server's receive materials name, and `read_payload` proves that the
  engine's packet reader then gives each of those payloads at its index
  (RFC 4253 §6-6.4, §7.3, by the reader's completeness obligation). -/

namespace EndToEnd.SecureShell
open Ssh SshSpec SshSpec.Interface SshSpec.Satisfiable

deriving instance DecidableEq for Ssh.EpochState

/-! ## The identification line -/

theorem identOk_complete {v : Ident} (h : v.SendValid) : identOk v = true := by
  obtain ⟨proto, software, comments, length⟩ := h
  unfold identOk
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  refine ⟨⟨⟨proto, software⟩, ?_⟩, length⟩
  cases hc : v.comments with
  | none => rfl
  | some c =>
    obtain ⟨zero, lf⟩ := comments c hc
    simp_all

/-- RFC 4253 §4.2: the identification reader of the example, computed. -/
def identifyC (b : List UInt8) : Option (Input × List UInt8) :=
  match recvClientIdent identMode b with
  | .ok (v, rest) =>
    if identOk v then some (.peerIdentification v, rest) else some (.invalidIdentification, rest)
  | .error .incomplete => none
  | .error _ => some (.invalidIdentification, [])

theorem identifyC_eq (b : List UInt8) : ctl.identify b = identifyC b := by
  show identifyOf b = identifyC b
  unfold identifyOf identifyC
  cases h : recvClientIdent identMode b with
  | ok res =>
    obtain ⟨v, rest⟩ := res
    by_cases valid : v.SendValid
    · simp only [cdecide_iff.mpr valid, identOk_complete valid, ↓reduceIte]
    · have bad : identOk v = false := by
        cases h : identOk v
        · rfl
        · exact absurd (identOk_sound h) valid
      have worse : cdecide v.SendValid = false := by
        cases h : cdecide v.SendValid
        · rfl
        · exact absurd (cdecide_iff.mp h) valid
      simp only [bad, worse, Bool.false_eq_true, ↓reduceIte]
  | error e => cases e <;> rfl

/-! ## The packet reader -/

/-- The conditions under which the example's writer frames each payload
as a sender may (`Satisfiable.encode_ok`), as a test. -/
def encodeConds (dir : Dir) (K : List KexOutput) (L : Limits) (pay : List (List UInt8)) : Bool :=
  (List.range pay.length).all fun i =>
    match epochAt toyPrims dir K (epochIdxExcept [] pay i) with
    | some s => !(pay.getD i []).isEmpty && decide ((pay.getD i []).length ≤ L.payload) &&
        decide ((unencOf s (pay.getD i [])).length + s.mac.len ≤ L.total) &&
        decide ((unencOf s (pay.getD i [])).length < 2 ^ 32 + 4)
    | none => false

theorem encodeConds_sound {dir : Dir} {K : List KexOutput} {L : Limits} {pay : List (List UInt8)}
    (h : encodeConds dir K L pay = true) :
    SendDirectionOk toyPrims dir K L pay (encode (epochAt toyPrims dir K) pay) := by
  apply encode_ok
  intro i hi
  have one := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  revert one
  cases hs : epochAt toyPrims dir K (epochIdxExcept [] pay i) with
  | none => simp
  | some s =>
    intro one
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at one
    have ne : pay.getD i [] ≠ [] := by
      intro e; have := one.1.1.1; rw [e] at this; cases this
    exact ⟨s, rfl, ne, one.1.1.2, one.1.2, one.2⟩

/-- The receive materials name these key exchange outputs, as a test. -/
def materialsOk (mats : List Material) (K : List KexOutput) : Bool :=
  mats.length == K.length && (List.range mats.length).all fun e =>
    match mats[e]? with
    | some m => decide (epochOf (some m) .c2s = epochAt Session.prims .c2s K (e + 1))
    | none => false

theorem materialsOk_sound {mats : List Material} {K : List KexOutput} (h : materialsOk mats K = true) :
    MaterialsAt Session.prims .c2s mats K := by
  unfold materialsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨h.1, fun e m found => ?_⟩
  have within : e < mats.length := by
    rcases Nat.lt_or_ge e mats.length with lt | ge
    · exact lt
    · rw [List.getElem?_eq_none ge] at found; cases found
  have one := List.all_eq_true.mp h.2 e (List.mem_range.mpr within)
  rw [found] at one
  exact of_decide_eq_true one

/-- The packet reader's test: the materials name `K`, the wire is the
writer's octets for `pay` under `K`, and each payload is one a sender may
frame. -/
noncomputable def readOk (mats : List Material) (K : List KexOutput) (pay : List (List UInt8)) (wire : List UInt8) :
    Bool :=
  materialsOk mats K && wire == encode (epochAt toyPrims .c2s K) pay && encodeConds .c2s K ownLimits pay

theorem prefix_getElem? {l m : List (List UInt8)} {i : Nat} {p : List UInt8} (pre : l <+: m)
    (at_i : l[i]? = some p) : m[i]? = some p := by
  obtain ⟨rest, rfl⟩ := pre
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp at_i).1]
  exact at_i

/-- RFC 4253 §6-6.4, §7.3: after a passing test, the engine's packet reader
gives each payload at its index. -/
theorem read_payload {mats : List Material} {K : List KexOutput} {pay : List (List UInt8)} {wire : List UInt8}
    {i : Nat} {p : List UInt8} (ok : readOk mats K pay wire = true) (at_i : pay[i]? = some p) :
    (ctl.payloads mats [] wire)[i]? = some p := by
  unfold readOk at ok
  simp only [Bool.and_eq_true, beq_iff_eq] at ok
  obtain ⟨⟨materials, rfl⟩, conds⟩ := ok
  have direction := encodeConds_sound conds
  have framed : DirectionWire SendPacket Session.prims .c2s K ownLimits pay
      (encode (epochAt toyPrims .c2s K) pay) [] true := Runs.dw_allowEmpty direction
  have pre := Session.obligations_prims.readComplete mats K [] _ (materialsOk_sound materials)
    pay (encode (epochAt toyPrims .c2s K) pay) [] (List.append_nil _).symm framed
  exact prefix_getElem? pre at_i

end EndToEnd.SecureShell
