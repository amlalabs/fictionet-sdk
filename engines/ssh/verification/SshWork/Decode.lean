import SshWork.Receive

/-! # Check 5: a received KEXINIT's name-lists are bounded by its payload

RFC 4253 section 7.1 negotiation walks the eight algorithm name-lists of
the client's KEXINIT (`negotiateBound`). Here the decoder (RFC 4251 section
5 name-lists, RFC 4253 section 7.1 field order) gives those lists at most
as many name bytes plus names as the payload has bytes:
`decode_kexinit_names`. The payload is what the transport opened from one
binary packet, so RFC 4253 section 6.1's packet limit (enforced by the
packet collector, `SshPacketFraming`, and the configured payload limit of
`SshPacketOpening`) bounds it in turn. Negotiation of one KEXINIT is thus
linear in the bytes received, times the width of our own offer. -/

set_option autoImplicit false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unreachableTactic false

namespace SshSpec.Counted

open Ssh SshSpec

/-! ## Parsers consume what they return -/

theorem bind_ok {α β : Type} {p : Ssh.Parser α} {f : α → Ssh.Parser β} {s : Bytes} {v : β}
    {r : Bytes} (h : (p >>= f) s = .ok (v, r)) :
    ∃ a t, p s = .ok (a, t) ∧ f a t = .ok (v, r) := by
  have shape : (p >>= f) s = (match p s with
      | .ok (a, t) => f a t
      | .error e => .error e) := by
    show (StateT.bind p f) s = _
    simp only [StateT.bind, bind, Except.bind]
    rcases p s with e | ⟨a, t⟩ <;> rfl
  rw [shape] at h
  rcases hp : p s with e | ⟨a, t⟩
  · rw [hp] at h; cases h
  · rw [hp] at h; exact ⟨a, t, rfl, h⟩

theorem pure_ok {α : Type} {x v : α} {s r : Bytes} (h : (pure x : Ssh.Parser α) s = .ok (v, r)) :
    x = v ∧ s = r := by
  have : (pure x : Ssh.Parser α) s = .ok (x, s) := rfl
  rw [this] at h
  cases h
  exact ⟨rfl, rfl⟩

theorem pTake_ok {n : Nat} {s v r : Bytes} (h : Ssh.pTake n s = .ok (v, r)) :
    v.length = n ∧ v.length + r.length = s.length := by
  unfold Ssh.pTake at h
  split at h
  · cases h
  · cases h
    rename_i enough
    simp only [List.length_take, List.length_drop]
    omega

theorem pByte_ok {s r : Bytes} {v : UInt8} (h : Ssh.pByte s = .ok (v, r)) : r.length + 1 = s.length := by
  unfold Ssh.pByte at h
  split at h
  · cases h
  · cases h; simp

theorem pU32_ok {s r : Bytes} {v : UInt32} (h : Ssh.pU32 s = .ok (v, r)) : r.length + 4 = s.length := by
  obtain ⟨b, t, hb, h⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := pure_ok h
  have := pTake_ok hb
  omega

theorem pStr_ok {s v r : Bytes} (h : Ssh.pStr s = .ok (v, r)) : v.length + 4 + r.length = s.length := by
  obtain ⟨n, t, hn, h⟩ := bind_ok h
  have := pU32_ok hn
  have := pTake_ok h
  omega

theorem pBool_ok {s r : Bytes} {v : Bool} (h : Ssh.pBool s = .ok (v, r)) : r.length + 1 = s.length := by
  obtain ⟨b, t, hb, h⟩ := bind_ok h
  obtain ⟨_, rfl⟩ := pure_ok h
  exact pByte_ok hb

theorem pEnd_ok {s r : Bytes} {v : Unit} (h : Ssh.pEnd s = .ok (v, r)) : r.length ≤ s.length := by
  unfold Ssh.pEnd at h
  split at h
  · cases h; simp
  · cases h

/-! ## Name-lists -/

theorem split_names (sep : UInt8) (d : Bytes) : names (Ssh.splitOnByte sep d) = d.length + 1 := by
  induction d with
  | nil => simp [Ssh.splitOnByte, names]
  | cons b r ih =>
    simp only [Ssh.splitOnByte]
    split
    · simp only [names, List.map_cons, List.sum_cons, List.length_nil, List.length_cons] at ih ⊢
      omega
    · split
      · rename_i none
        exact absurd none (by
          cases r with
          | nil => simp [Ssh.splitOnByte]
          | cons b' r' => simp only [Ssh.splitOnByte]; split <;> (try split) <;> simp)
      · rename_i x xs same
        rw [same] at ih
        simp only [names, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
        omega

theorem splitNameList_names {d : Bytes} {l : List Bytes} (h : Ssh.splitNameList d = some l) :
    names l ≤ d.length + 1 := by
  unfold Ssh.splitNameList at h
  split at h
  · cases h; simp [names]
  · dsimp only at h
    split at h
    · cases h; rw [split_names]
    · cases h

/-- RFC 4251 section 5: a decoded name-list's names and their bytes are
within the bytes it was read from. -/
theorem pNameList_ok {s r : Bytes} {l : List Bytes} (h : Ssh.pNameList s = .ok (l, r)) :
    names l + 3 + r.length ≤ s.length := by
  obtain ⟨d, t, hd, h⟩ := bind_ok h
  have := pStr_ok hd
  rcases found : Ssh.splitNameList d with _ | l'
  · simp only [found] at h
    cases h
  · simp only [found] at h
    obtain ⟨rfl, rfl⟩ := pure_ok h
    have := splitNameList_names found
    omega

/-! ## KEXINIT (RFC 4253 section 7.1) -/

theorem decode_ok {ctx : Ssh.Ctx} {payload : Bytes} {m : Message}
    (h : Ssh.decodeMsg ctx payload = .ok m) :
    ∃ n body r, payload = n :: body ∧ Ssh.pBody ctx n body = .ok (m, r) := by
  unfold Ssh.decodeMsg at h
  split at h
  · cases h
  · rename_i n body
    simp only [StateT.run', StateT.run, Functor.map, Except.map] at h
    split at h
    · cases h
    · rename_i v same
      cases h
      exact ⟨n, body, v.2, rfl, by rw [same]⟩

/-- The name-list bytes a decoded message's KEXINIT negotiation reads; none
for any other message. -/
def kexNames : Message → Nat
  | .kexinit k => kexinitNames k
  | _ => 0

/-- A parser whose KEXINIT results read no more name bytes than it consumed. -/
def Good (p : Ssh.Parser Message) : Prop :=
  ∀ s m r, p s = .ok (m, r) → kexNames m ≤ s.length

/-- Every branch of the message decoder: number 20 consumes at least its
name-lists; every other number decodes a message other than KEXINIT. -/
theorem good_pBody (ctx : Ssh.Ctx) (n : UInt8) : Good (Ssh.pBody ctx n) := by
  unfold Ssh.pBody
  repeat' split
  all_goals intro s m r h
  all_goals first
    | (repeat (obtain ⟨_, _, _, h⟩ := bind_ok h)
       obtain ⟨rfl, -⟩ := pure_ok h
       simp [kexNames]; done)
    | (obtain ⟨cookie, t0, h0, h⟩ := bind_ok h
       obtain ⟨kex, t1, h1, h⟩ := bind_ok h
       obtain ⟨hk, t2, h2, h⟩ := bind_ok h
       obtain ⟨ec, t3, h3, h⟩ := bind_ok h
       obtain ⟨es, t4, h4, h⟩ := bind_ok h
       obtain ⟨mc, t5, h5, h⟩ := bind_ok h
       obtain ⟨ms, t6, h6, h⟩ := bind_ok h
       obtain ⟨cc, t7, h7, h⟩ := bind_ok h
       obtain ⟨cs, t8, h8, h⟩ := bind_ok h
       obtain ⟨lc, t9, h9, h⟩ := bind_ok h
       obtain ⟨ls, t10, h10, h⟩ := bind_ok h
       obtain ⟨f, t11, h11, h⟩ := bind_ok h
       obtain ⟨rv, t12, h12, h⟩ := bind_ok h
       obtain ⟨u, t13, h13, h⟩ := bind_ok h
       obtain ⟨rfl, -⟩ := pure_ok h
       have := (pTake_ok h0).2
       have := pNameList_ok h1
       have := pNameList_ok h2
       have := pNameList_ok h3
       have := pNameList_ok h4
       have := pNameList_ok h5
       have := pNameList_ok h6
       have := pNameList_ok h7
       have := pNameList_ok h8
       have := pNameList_ok h9
       have := pNameList_ok h10
       have := pBool_ok h11
       have := pU32_ok h12
       have := pEnd_ok h13
       simp only [kexNames, kexinitNames]
       omega)

/-- RFC 4253 section 7.1: the eight algorithm name-lists of a decoded KEXINIT
have at most as many name bytes plus names as the payload has bytes. -/
theorem decode_kexinit_names {ctx : Ssh.Ctx} {payload : Bytes} {k : KexInit}
    (h : Ssh.decodeMsg ctx payload = .ok (.kexinit k)) : kexinitNames k ≤ payload.length := by
  obtain ⟨n, body, r, rfl, hb⟩ := decode_ok h
  have := good_pBody ctx n body _ r hb
  simp only [kexNames] at this
  simp only [List.length_cons]
  omega

/-- A KEXINIT the engine receives through the transport adapter
(`Interface.PayloadInput`, not the discarded wrong guess) costs at most
twice the negotiation bound in the payload's length: linear in the bytes of
the payload, times the width of our own offer. -/
theorem receive_kexinit_per_byte {c : Config} {s : State} {payload : Bytes} {k : KexInit}
    (decoded : Ssh.decodeMsg (Interface.recvCtx s payload) payload = .ok (.kexinit k)) :
    receiveBound c s (.kexinit k) ≤
      4 * (offerWidth (ownOffer c s) + 25) * (payload.length + 1) +
        56 * offerWidth (ownOffer c s) + payload.length + 50 := by
  have bytes := decode_kexinit_names decoded
  have mono : negotiateBound (ownOffer c s) k ≤
      2 * (offerWidth (ownOffer c s) + 11) * (payload.length + 1) := by
    unfold negotiateBound
    exact Nat.mul_le_mul_left _ (by omega)
  show 2 * negotiateBound (ownOffer c s) k + kexinitNames k + strictBound (ownOffer c s) k + 45 ≤ _
  unfold strictBound
  have : 4 * (offerWidth (ownOffer c s) + 25) * (payload.length + 1) =
      2 * (2 * (offerWidth (ownOffer c s) + 11) * (payload.length + 1)) +
        56 * (payload.length + 1) := by grind
  omega

#print axioms decode_kexinit_names
#print axioms receive_kexinit_per_byte

end SshSpec.Counted
