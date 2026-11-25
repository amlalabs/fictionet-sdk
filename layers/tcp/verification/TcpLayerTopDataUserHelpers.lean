import TcpLayerTopDataUser
import TcpLayerTopDataRelOnTime
import TcpLayerTopDataArriveText

/-! # Shared helpers for Phase 2 `call_send` and `call_receive`

Pure `TcpProtoSpec`, `Ring`, `SlotSome`, and `TcpTopInv` preservation helpers
shared by `TcpLayerTopDataSend` and `TcpLayerTopDataRecv`:
* `sentBefore_false_of_ge_max`: proves `sentBefore a p (UInt32.ofNat y) = false`
  for any `ValidTraceUntimed` trace `p` and any `y` in `[max, una + 2^31)`.
* `IsDataUserEntry` preservation of `sendStream`, `written`, `receivedStream`,
  `sentNew`, `lastCall`, `nagleOn`, `reportsOn`, `diffservNow`, `ttlNow`,
  `openedPassively`, `listening`, `listens`, `connectionLive`, `closeCall`,
  `abortCall`, and `receiveState` / `peerFinSeq` / `rcvdData`.
* `ringByteAt` / `ringBytes` / `tcpOcts` / `recv_early_bytes` index helpers.
* Shared `SlotSome`, `ClockInv`, `HostQueueInv`, `NotBeforeInv`, `DueInv`, and
  `tcpTopRel_snoc_hostRefused` preservation lemmas for single-slot `host_send` /
  `host_receive` transitions.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRfc
open TcpLayerTopDataKept TcpLayerTopDataRelOnTime

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataUserHelpers

/-! ## `UInt32` modular arithmetic & `sentBefore_false_of_ge_max` -/

private theorem u32_sub_toNat (a b : UInt32) :
    (a - b).toNat = (a.toNat + 4294967296 - b.toNat) % 4294967296 := by
  have ha : a.toBitVec.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toBitVec.toNat < 4294967296 := b.toBitVec.isLt
  change (a.toBitVec - b.toBitVec).toNat = (a.toBitVec.toNat + 4294967296 - b.toBitVec.toNat) % 4294967296
  rw [BitVec.toNat_sub]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]; omega

private theorem u32_add_toNat (a b : UInt32) :
    (a + b).toNat = (a.toNat + b.toNat) % 4294967296 := by
  change (a.toBitVec + b.toBitVec).toNat = (a.toBitVec.toNat + b.toBitVec.toNat) % 4294967296
  rw [BitVec.toNat_add]

private theorem u32_ofNat_toNat (n : Nat) :
    (UInt32.ofNat n).toNat = n % 4294967296 := by
  change (BitVec.ofNat 32 n).toNat = n % 4294967296
  rw [BitVec.toNat_ofNat]

private theorem u32_eq_of_toNat_eq {a b : UInt32} (h : a.toNat = b.toNat) : a = b :=
  UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq h)

private theorem u32_add_assoc (a b c : UInt32) : a + b + c = a + (b + c) := by
  apply u32_eq_of_toNat_eq
  rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_add_toNat]
  omega

private theorem u32_add_sub_assoc (a b c : UInt32) : a + b - c = (a - c) + b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega

private theorem u32_add_sub_add_left (a b c : UInt32) : (a + b) - (a + c) = b - c := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega

private theorem u32_add_sub_add_right (a b c : UInt32) : (a + c) - (b + c) = a - b := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat, u32_add_toNat, u32_sub_toNat]
  omega

private theorem u32_add_zero (a : UInt32) : a + 0 = a := by
  apply u32_eq_of_toNat_eq
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  rw [u32_add_toNat]; show (a.toNat + 0) % 4294967296 = a.toNat; omega

private theorem u32_ofNat_sub_ofNat {a b : Nat} (hle : a ≤ b) (hlt : b - a < 4294967296) :
    (UInt32.ofNat b - UInt32.ofNat a).toNat = b - a := by
  rw [u32_sub_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
  have hq1 : a = 4294967296 * (a / 4294967296) + a % 4294967296 := (Nat.div_add_mod a 4294967296).symm
  have hq2 : b = 4294967296 * (b / 4294967296) + b % 4294967296 := (Nat.div_add_mod b 4294967296).symm
  have hm1 : a % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hm2 : b % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have h2 : (b % 4294967296 + 4294967296 - a % 4294967296) % 4294967296 = (b - a) % 4294967296 := by omega
  rw [h2, Nat.mod_eq_of_lt hlt]

private theorem u32_add_sub_cancel_left (a b : UInt32) :
    (a + b - a).toNat = b.toNat := by
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  rw [u32_sub_toNat, u32_add_toNat]
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  omega

theorem u32_sub_add_split (a b c : UInt32) :
    (c - a).toNat = ((c - b).toNat + (b - a).toNat) % 4294967296 := by
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hc : c.toNat < 4294967296 := c.toBitVec.isLt
  rw [u32_sub_toNat, u32_sub_toNat, u32_sub_toNat]
  omega

private theorem lt32_iff (a b : UInt32) :
    lt32 a b = true ↔ 0 < (b - a).toNat ∧ (b - a).toNat < 2147483648 := by
  have ha : a.toNat < 4294967296 := a.toBitVec.isLt
  have hb : b.toNat < 4294967296 := b.toBitVec.isLt
  have hsub := u32_sub_toNat b a
  have hva : SerialArithmetic.Valid 32 a.toNat := ⟨by omega, by unfold SerialArithmetic.modulus; omega⟩
  have hvb : SerialArithmetic.Valid 32 b.toNat := ⟨by omega, by unfold SerialArithmetic.modulus; omega⟩
  have hhf : SerialArithmetic.half 32 = 2147483648 := by
    unfold SerialArithmetic.half SerialArithmetic.modulus; decide
  simp only [lt32, SerialArithmetic.classify, SerialArithmetic.tcpBits, hva, hvb, and_self,
    ↓reduceIte, hhf, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega

private theorem le32_iff (a b : UInt32) :
    le32 a b = true ↔ (b - a).toNat < 2147483648 := by
  unfold le32
  simp only [Bool.or_eq_true, beq_iff_eq, lt32_iff]
  constructor
  · rintro (rfl | ⟨_, h⟩)
    · simp
    · exact h
  · intro h
    by_cases h0 : (b - a).toNat = 0
    · left
      have ha : a.toNat < 4294967296 := a.toBitVec.isLt
      have hb : b.toNat < 4294967296 := b.toBitVec.isLt
      rw [u32_sub_toNat] at h0
      exact u32_eq_of_toNat_eq (by omega)
    · right; exact ⟨by omega, h⟩

private theorem lt32_irrefl (a : UInt32) : lt32 a a = false := by
  cases h : lt32 a a with
  | false => rfl
  | true => have := (lt32_iff a a).mp h; simp at this

private theorem withPrefix_snoc_uh (p : List Event) (e : Event) :
    withPrefix (p ++ [e]) = withPrefix p ++ [(p, e)] := by
  have haux : ∀ acc xs, withPrefixAux acc (xs ++ [e]) = withPrefixAux acc xs ++ [(acc ++ xs, e)] := by
    intro acc xs
    induction xs generalizing acc with
    | nil => simp [withPrefixAux]
    | cons a t ih =>
      simp only [List.cons_append, withPrefixAux]
      rw [ih (acc ++ [a]), List.append_assoc]
      simp
  unfold withPrefix
  simpa using haux [] p

private theorem decode_data_length_le {net : Network} {seg : Segment} {bs : Bytes}
    (henc : Encodes net seg bs) : seg.data.length ≤ 65535 := by
  have hdec := henc.1
  unfold TcpProtoSpec.decode at hdec
  split at hdec
  · cases hdec
  · split at hdec
    · cases hdec
    · rename_i hle
      have hmax : maxSegmentLen net ≤ 65535 := by cases net <;> simp [maxSegmentLen]
      have hbs : bs.length ≤ 65535 := by omega
      dsimp only at hdec
      split at hdec
      · cases hdec
      · split at hdec
        · cases hdec
        · split at hdec
          · cases hdec
          · cases hopt : parseOptions (optionArea bs) with
            | error _ => rw [hopt] at hdec; cases hdec
            | ok os =>
              rw [hopt] at hdec
              injection hdec with hseg
              rw [← hseg]
              show (payload bs).length ≤ 65535
              unfold payload
              rw [List.length_drop]
              omega

private theorem sndShiftNow_le_14 {v : IpVersion} {r : Nat} {a : Agreed}
    {pre : List Event} {ev : Event}
    (hag : AgreedOk v r (pre ++ [ev]) a) :
    sndShiftNow a pre ≤ 14 := by
  unfold sndShiftNow
  by_cases hcond : (handshakeSeen pre && windowScaleSeen pre) = true
  · simp only [hcond, ↓reduceIte]
    simp only [Bool.and_eq_true] at hcond
    have hhs_mono : handshakeSeen (pre ++ [ev]) = true := by
      unfold handshakeSeen at hcond ⊢
      have h1 := Bool.and_eq_true _ _ |>.mp hcond.1
      have hps : (peerSyn (pre ++ [ev])).isSome = true := by
        unfold peerSyn rxs at h1 ⊢
        rw [List.filterMap_append, List.find?_append]
        cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
        | none => rw [h0] at h1; simp at h1
        | some _ => simp
      have hos : (ourSyns (pre ++ [ev])).isEmpty = false := by
        unfold ourSyns txs at h1 ⊢
        rw [List.filterMap_append, List.map_append, List.filter_append]
        cases h0 : ((List.filterMap Event.tx? pre).map (·.seg)).filter (·.isSyn) with
        | nil => rw [h0] at h1; simp at h1
        | cons _ _ => simp
      simp [hps, hos]
    have hws_mono : windowScaleSeen (pre ++ [ev]) = true := by
      unfold windowScaleSeen at hcond ⊢
      have h1 := Bool.and_eq_true _ _ |>.mp hcond.2
      have ho : (ourSyns (pre ++ [ev])).any (fun s => !s.wsValues.isEmpty) = true := by
        obtain ⟨s, hs, hne⟩ := List.any_eq_true.mp h1.1
        refine List.any_eq_true.mpr ⟨s, ?_, hne⟩
        unfold ourSyns txs at hs ⊢
        rw [List.filterMap_append, List.map_append, List.filter_append]
        exact List.mem_append_left _ hs
      have hp : (peerSyns (pre ++ [ev])).any (fun s => !s.wsValues.isEmpty) = true := by
        obtain ⟨s, hs, hne⟩ := List.any_eq_true.mp h1.2
        refine List.any_eq_true.mpr ⟨s, ?_, hne⟩
        unfold peerSyns rxs at hs ⊢
        simp only [List.mem_filterMap, id_eq, List.mem_cons, List.not_mem_nil, or_false] at hs ⊢
        obtain ⟨x, hx, rfl⟩ := hs
        rcases hx with hx1 | hx2
        · refine ⟨some s, Or.inl ?_, rfl⟩
          rw [List.filterMap_append, List.find?_append]
          cases h0 : (List.filterMap Event.rx? pre).find? (fun r => r.seg.isInitialSyn && r.d.action == .process) with
          | none => simp [h0] at hx1
          | some r0 =>
            simp only [h0, Option.map_some] at hx1 ⊢
            exact hx1
        · refine ⟨some s, Or.inr ?_, rfl⟩
          rw [withPrefix_snoc_uh, List.findSome?_append, ← hx2]
          rfl
      simp [ho, hp]
    have hag2 := (hag.2 hhs_mono).1
    by_cases hcr : crossingSyns (pre ++ [ev]) = true
    · simp only [hcr, ↓reduceIte, hws_mono] at hag2
      obtain ⟨_, _, _, sc, _, hsh⟩ := hag2
      rw [hsh]; unfold effectiveShift maxShift; exact Nat.min_le_right _ _
    · simp only [hcr, Bool.false_eq_true, ↓reduceIte] at hag2
      rcases hag2 with ⟨⟨_, h0⟩, _⟩ | ⟨_, ⟨_, _, sc, _, hsh⟩, _⟩
      · omega
      · rw [hsh]; unfold effectiveShift maxShift; exact Nat.min_le_right _ _
  · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; omega

private theorem peerWindow_le_of_shift_le (seg : Segment) (shift : Nat) (hsh : shift ≤ 14) :
    peerWindow seg shift ≤ 1073725440 := by
  unfold peerWindow
  have hw : seg.header.window.toNat ≤ 65535 := by
    have := seg.header.window.toBitVec.isLt; simp at this; omega
  have hp : 2 ^ shift ≤ 2 ^ 14 := Nat.pow_le_pow_right (by omega) hsh
  have h1 : seg.header.window.toNat * 2 ^ shift ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul hw hp
  have h14 : 65535 * 2 ^ 14 = 1073725440 := by decide
  split <;> omega

theorem sndState_snoc (a : Agreed) (p : List Event) (e : Event) :
    sndState a (p ++ [e]) = sndStep a (sndState a p) (p, e) := by
  unfold sndState
  rw [withPrefix_snoc_uh, List.foldl_append]
  rfl

private theorem sentOctets_snoc (a : Agreed) (p : List Event) (e : Event) :
    sentOctets a (p ++ [e]) =
      match e with
      | .sent t =>
        if t.seg.header.flags.rst || keepAliveForm (sndState a p) t.seg then sentOctets a p else
        let inside := match peerAckWindow a p with
          | none => false
          | some (ak, w) => (List.range t.seg.data.length).all
              (fun i => inRange32 ak w (t.seg.firstDataSeq + UInt32.ofNat i))
        (List.range t.seg.data.length).foldl (fun hs i =>
          let y := t.seg.firstDataSeq + UInt32.ofNat i
          let ed := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
          if hs.any (fun h => h.seq == y) then
            hs.map (fun h => if h.seq == y then
              { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil ed then ed else h.keepUntil }
              else h)
          else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                        count := 1, originalInWindow := inside, keepUntil := ed }]) (sentOctets a p)
      | .received _ =>
        let before := sndState a p
        let after := sndState a (p ++ [e])
        if lt32 before.una after.una then
          (sentOctets a p).filter (fun h => !le32 h.keepUntil after.una)
        else sentOctets a p
      | _ => sentOctets a p := by
  unfold sentOctets
  rw [withPrefix_snoc_uh, List.foldl_append]
  rfl

private theorem ourFinSeq_snoc (p : List Event) (e : Event) :
    ourFinSeq (p ++ [e]) =
      match ourFinSeq p with
      | some f => some f
      | none =>
        match e with
        | .sent t => if t.seg.header.flags.fin && !t.seg.header.flags.rst then some (finSeqOf t.seg) else none
        | _ => none := by
  unfold ourFinSeq txs
  rw [List.filterMap_append, List.find?_append]
  cases hf : (List.filterMap Event.tx? p).find? (fun t => t.seg.header.flags.fin && !t.seg.header.flags.rst) with
  | some t => simp
  | none =>
    cases e with
    | sent t =>
      simp only [Option.map_none, List.filterMap_cons, Event.tx?, List.filterMap_nil,
        Option.none_or, List.find?_cons]
      cases h : (t.seg.header.flags.fin && !t.seg.header.flags.rst) <;> simp
    | _ => simp [Event.tx?]

/-- Inductive invariant on `(sndState a p, sentOctets a p)` over any trace `p`
whose events all satisfy `EventOk`. -/
private def SndOctetsInv (a : Agreed) (p : List Event) : Prop :=
  let st := sndState a p
  (st.iss = none →
    sentOctets a p = [] ∧ st.synAcked = false ∧ st.wnd = none ∧ ourFinSeq p = none ∧
    ourSyns p = [] ∧
    (ended p = false → pendingAbort a p = false →
      ((peerSyn p).isSome = false ∧ ∀ q ∈ owedReplies a p, ∃ o, q = .rst o) ∨
      (awaitingRstClose p = true ∧ ∃ o, owedReplies a p = [.rst o]) ∨
      ∃ rsts tail, (∀ q ∈ rsts, ∃ o, q = .rst o) ∧ owedReplies a p = rsts ++ .synAck :: tail)) ∧
  (∀ iss, st.iss = some iss →
    (st.synAcked = false → st.una = iss ∧ 1 ≤ (st.nxt - st.una).toNat) ∧
    (st.wnd = none → st.una = iss)) ∧
  (st.synAcked = true → (peerSyn p).isSome = true) ∧
  (∀ f, ourFinSeq p = some f → st.iss.isSome = true ∧ st.nxt = f + 1 ∧ (peerSyn p).isSome = true) ∧
  (∀ w1 w2 w, st.wnd = some (w1, w2, w) → w ≤ 1073725440) ∧
  (st.iss.isSome = true →
    (st.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq p).isSome then 1 else 0) ∧
    ∀ h ∈ sentOctets a p,
      1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
      1 ≤ (h.keepUntil - st.una).toNat ∧ (h.keepUntil - st.una).toNat ≤ (st.nxt - st.una).toNat)

private theorem owedReplies_snoc (a : Agreed) (p : List Event) (e : Event) :
    owedReplies a (p ++ [e]) = owedStep a (owedReplies a p) (p, e) := by
  unfold owedReplies
  rw [withPrefix_snoc_uh, List.foldl_append]; rfl

private theorem ended_snoc (p : List Event) (e : Event) :
    ended (p ++ [e]) = (ended p || match e with
      | .closed _ _ => true
      | .received r => r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen
      | .sent _ => awaitingRstClose p
      | _ => false) := by
  unfold ended
  rw [withPrefix_snoc_uh, List.any_append]
  cases e <;> simp

private theorem pendingAbort_snoc_nonSent (a : Agreed) (p : List Event) (e : Event)
    (hns : ∀ t, e ≠ .sent t) :
    pendingAbort a (p ++ [e]) = false := by
  unfold pendingAbort
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
  simp only [List.getLast?_singleton]
  cases e with
  | sent t => exact False.elim (hns t rfl)
  | _ => rfl

private theorem isSyn_of_process_of_peerSyn_none {net : Network} {cfg : LocalConfig} {a : Agreed}
    {pre : List Event} {r : Rx}
    (hev_ok : EventOk net cfg a (pre, .received r))
    (hps0 : ¬ (peerSyn pre).isSome = true)
    (hact : r.d.action = .process) :
    r.seg.isSyn = true := by
  have hro := hev_ok.2.2.2.2.2.2
  have hdis : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = false := by
    have h1 := hro.2.2.2.2.2.2.2.1
    by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
    · simp only [hd, ↓reduceIte] at h1; rw [hact] at h1; cases h1
    · exact Bool.eq_false_iff.mpr hd
  have hao := hro.2.2.2.2.2.2.2.1
  simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hao
  unfold ActionOk at hao
  have hph_not_sync : phase a pre = .start ∨ phase a pre = .synSent := by
    unfold phase established
    have hpsf : (peerSyn pre).isSome = false := Bool.eq_false_iff.mpr hps0
    simp only [hpsf, Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    split <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hph_not_sync with hph0 | hph0
  · rw [hph0] at hao
    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hao
    by_cases ha : r.seg.header.flags.ack = true
    · simp only [ha, ↓reduceIte] at hao
      cases hrf : r.seg.header.flags.rst <;> (simp only [hrf, Bool.false_eq_true, ↓reduceIte] at hao; rw [hact] at hao; cases hao)
    · simp only [ha, ↓reduceIte] at hao
      by_cases hrf : r.seg.header.flags.rst = true
      · simp only [hrf, ↓reduceIte] at hao; rw [hact] at hao; cases hao
      · simp only [hrf, ↓reduceIte] at hao
        by_cases hsy : r.seg.header.flags.syn = true
        · exact hsy
        · simp only [hsy, ↓reduceIte] at hao; rw [hact] at hao; cases hao
  · rw [hph0] at hao
    simp only [show (Phase.synSent != Phase.start) = true from rfl, Bool.true_and] at hao
    split at hao
    · rw [hact] at hao; cases hao
    · split at hao
      · rw [hact] at hao; split at hao <;> cases hao
      · split at hao
        · rw [hact] at hao; split at hao <;> cases hao
        · split at hao
          · rename_i hsy; exact hsy
          · rw [hact] at hao; cases hao

private theorem sndOctetsInv_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe) :
    SndOctetsInv a p := by
  induction p using List.reverseRecOn with
  | nil =>
    refine ⟨fun _ => ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ => Or.inl ⟨rfl, fun _ h => by cases h⟩⟩,
      (fun _ h => by cases h), (fun h => by cases h),
      (fun _ h => by simp [ourFinSeq, txs] at h), (fun _ _ _ h => by cases h), (fun h => by cases h)⟩
  | append_singleton pre ev ih =>
    have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
      hevs pe (by rw [withPrefix_snoc_uh]; exact List.mem_append_left _ hpe)
    have hev_ok : EventOk net cfg a (pre, ev) :=
      hevs (pre, ev) (by rw [withPrefix_snoc_uh]; exact List.mem_append_right _ List.mem_cons_self)
    obtain ⟨hnone, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩ := ih hpre_evs
    set st := sndState a pre
    set st' := sndState a (pre ++ [ev])
    have hst'_eq : st' = sndStep a st (pre, ev) := sndState_snoc a pre ev
    have hfin'_eq := ourFinSeq_snoc pre ev
    have hnoop : ∀ (e0 : Event),
        (∀ t, e0 ≠ .sent t) → (∀ r, e0 ≠ .received r) →
        sndState a (pre ++ [e0]) = st →
        ourFinSeq (pre ++ [e0]) = ourFinSeq pre →
        EventOk net cfg a (pre, e0) →
        SndOctetsInv a (pre ++ [e0]) := by
      intro e0 hns hnr hst_id hfin_id hev0
      have hso_id : sentOctets a (pre ++ [e0]) = sentOctets a pre := by
        rw [sentOctets_snoc]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => rfl
      have hps_id : peerSyn (pre ++ [e0]) = peerSyn pre := by
        unfold peerSyn rxs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.rx?]
      have hos_id : ourSyns (pre ++ [e0]) = ourSyns pre := by
        unfold ourSyns txs; rw [List.filterMap_append]
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | _ => simp [Event.tx?]
      unfold SndOctetsInv; dsimp only
      rw [hst_id, hso_id, hps_id, hfin_id, hos_id]
      refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
      refine ⟨a1, a2, a3, a4, a5, fun hend' hpa' => ?_⟩
      have how_or : (∃ t c, e0 = .closed t c) ∨ owedReplies a (pre ++ [e0]) = owedReplies a pre := by
        cases e0 with
        | sent t => exact False.elim (hns t rfl)
        | received r => exact False.elim (hnr r rfl)
        | closed t c => exact Or.inl ⟨t, c, rfl⟩
        | _ => right; rw [owedReplies_snoc]; rfl
      rcases how_or with ⟨t, c, rfl⟩ | how_id
      · rw [ended_snoc] at hend'; simp at hend'
      · have hpa_pre : pendingAbort a pre = false := by
          by_contra hc
          have ⟨_, hcl⟩ := hev0.2.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          dsimp only at hcl
          rw [hcl, ended_snoc] at hend'; simp at hend'
        have ha6 := a6 hev0.2.1 hpa_pre
        have hrc_f : awaitingRstClose pre = false := by
          by_contra hc
          have ⟨t, htx⟩ := hev0.2.2.1 (Bool.eq_true_of_not_eq_false hc)
          exact hns t htx
        rw [how_id]
        rcases ha6 with h1 | ⟨h2, _⟩ | h3
        · exact Or.inl h1
        · rw [hrc_f] at h2; cases h2
        · exact Or.inr (Or.inr h3)
    cases ev with
    | cwndReduced _ | closeRequested _ | pathMtuReduced _ _ | pathMtuConfirmed _ _ | pathProbeRequested _ _ _ | closed _ _ =>
      exact hnoop _ (fun _ h => by cases h) (fun _ h => by cases h) hst'_eq
        (by rw [hfin'_eq]; cases ourFinSeq pre <;> rfl) hev_ok
    | received r =>
      have hfin_id : ourFinSeq (pre ++ [.received r]) = ourFinSeq pre := by
        rw [hfin'_eq]; cases ourFinSeq pre <;> rfl
      have hps_mono : (peerSyn pre).isSome = true → (peerSyn (pre ++ [.received r])).isSome = true := by
        intro h
        unfold peerSyn rxs at h ⊢
        rw [List.filterMap_append, List.find?_append]
        cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
        | none => rw [h0] at h; cases h
        | some _ => simp
      have hso_eq := sentOctets_snoc a pre (.received r)
      have hsh_le : sndShiftNow a pre ≤ 14 := sndShiftNow_le_14 hev_ok.1
      have hpw_le : peerWindow r.seg (sndShiftNow a pre) ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg (sndShiftNow a pre) hsh_le
      have hpw0_le : peerWindow r.seg 0 ≤ 1073725440 :=
        peerWindow_le_of_shift_le r.seg 0 (by omega)
      -- Analyze `sndStep` on `.received r`
      by_cases hcond1 : (r.d.action == .process && r.seg.header.flags.ack && st.iss.isSome) = true
      · simp only [sndStep, hcond1, ↓reduceIte] at hst'_eq
        have hiss_some : st.iss.isSome = true := by
          simp only [Bool.and_eq_true] at hcond1; exact hcond1.2
        obtain ⟨iss, hiss⟩ := Option.isSome_iff_exists.mp hiss_some
        obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
        have hst'_iss : st'.iss = some iss := by rw [hst'_eq, hiss]
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]
        have hst'_iss_some : st'.iss.isSome = true := by rw [hst'_iss]; rfl
        have hps_on_ack : (r.d.action == .process && r.seg.header.flags.ack) = true →
            (peerSyn (pre ++ [.received r])).isSome = true := by
          intro hpa
          by_cases hps0 : (peerSyn pre).isSome = true
          · exact hps_mono hps0
          · have hact : r.d.action = .process := by
              simp only [Bool.and_eq_true, beq_iff_eq] at hpa; exact hpa.1
            have hr_syn : r.seg.isSyn = true := isSyn_of_process_of_peerSyn_none hev_ok hps0 hact
            unfold peerSyn rxs
            rw [List.filterMap_append, List.find?_append]
            cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
            | some _ => simp
            | none => simp [Event.rx?, hr_syn, hact]
        let ak := r.seg.header.ack
        let adv := lt32 st.una ak && le32 ak st.nxt
        have hst'_una : st'.una = if adv then ak else st.una := by rw [hst'_eq]
        unfold SndOctetsInv
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hfin_id]
        refine ⟨(fun h => by rw [hst'_iss] at h; cases h), ?_, ?_, ?_, ?_, ?_⟩
        · intro iss' hiss'
          obtain rfl := Option.some.inj (hiss'.symm.trans hst'_iss)
          refine ⟨fun hnsa => ?_, fun hnw => ?_⟩
          · have hnsa0 : st.synAcked = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff] at hnsa; exact hnsa.1
            have huna0 : st.una = iss' := ((hiss_eq iss' hiss).1 hnsa0).1
            have hpos0 : 1 ≤ (st.nxt - st.una).toNat := ((hiss_eq iss' hiss).1 hnsa0).2
            have hnadv : adv = false := by
              rw [hst'_eq] at hnsa; simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff] at hnsa
              rcases hnsa.2 with h1 | h2
              · exfalso; simp [hiss, huna0] at h1
              · exact Bool.and_eq_false_iff.mpr h2
            rw [hst'_una, hst'_nxt, hnadv]; exact ⟨huna0, hpos0⟩
          · have hnw0 : st.wnd = none := by
              rw [hst'_eq] at hnw; dsimp only at hnw; split_ifs at hnw
              exact hnw
            have hnadv : adv = false := by
              by_contra hadv
              have hadv_t : adv = true := Bool.eq_true_of_not_eq_false hadv
              have h1 : (le32 st.una r.seg.header.ack && le32 r.seg.header.ack st.nxt) = true := by
                simp only [adv, ak, Bool.and_eq_true, lt32_iff, le32_iff] at hadv_t ⊢
                exact ⟨hadv_t.1.2, hadv_t.2⟩
              rw [hst'_eq] at hnw; dsimp only at hnw
              simp only [h1, hnw0, Bool.or_true, Bool.and_true, ↓reduceIte] at hnw
              cases hnw
            rw [hst'_una, hnadv]; exact (hiss_eq iss' hiss).2 hnw0
        · intro _
          exact hps_on_ack (Bool.and_eq_true _ _ |>.mp hcond1).1
        · intro f hf
          exact ⟨hst'_iss_some, hst'_nxt.trans (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; dsimp only at hw; split_ifs at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw_le
          · exact hwnd_le w1 w2 w hw
        · intro _
          by_cases hadv : adv = true
          · have huna_eq : st'.una = ak := by rw [hst'_una, hadv]; rfl
            have hlt_ak : lt32 st.una ak = true := (Bool.and_eq_true _ _ |>.mp hadv).1
            have hle_ak : le32 ak st.nxt = true := (Bool.and_eq_true _ _ |>.mp hadv).2
            have hak_lt := (lt32_iff st.una ak).mp hlt_ak
            have hnxt_split := u32_sub_add_split st.una ak st.nxt
            have hnxt_ak_lt := (le32_iff ak st.nxt).mp hle_ak
            have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
              cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
            have hnxt'_le : (st'.nxt - st'.una).toNat < (st.nxt - st.una).toNat := by
              rw [hst'_nxt, huna_eq]; omega
            refine ⟨by omega, fun h hh => ?_⟩
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
              huna_eq, hlt_ak] at hh
            simp only [↓reduceIte, List.mem_filter, Bool.not_eq_true'] at hh
            obtain ⟨h1, h2, h3, h4⟩ := hheld h hh.1
            have hnot_le : ¬ (ak - h.keepUntil).toNat < 2147483648 := by
              intro hc; have := (le32_iff h.keepUntil ak).mpr hc; rw [hh.2] at this; cases this
            have hlt_ka : (ak - h.keepUntil).toNat < 4294967296 := (ak - h.keepUntil).toBitVec.isLt
            have hlt_ku : (h.keepUntil - ak).toNat < 4294967296 := (h.keepUntil - ak).toBitVec.isLt
            have hsplit_h := u32_sub_add_split st.una h.keepUntil ak
            have hka_gt : (ak - st.una).toNat < (h.keepUntil - st.una).toNat := by
              have hku_lt : (h.keepUntil - st.una).toNat < 2147483648 := by omega
              have hdiff := u32_sub_add_split st.una ak h.keepUntil
              by_contra hle_ku
              have hsub_eq : (ak - h.keepUntil).toNat = (ak - st.una).toNat - (h.keepUntil - st.una).toNat := by omega
              omega
            have hdiff2 := u32_sub_add_split st.una ak h.keepUntil
            have hku_ak : (h.keepUntil - ak).toNat = (h.keepUntil - st.una).toNat - (ak - st.una).toNat := by omega
            rw [hst'_nxt, huna_eq]
            exact ⟨h1, h2, by omega, by omega⟩
          · have hadv_f : adv = false := Bool.eq_false_iff.mpr hadv
            have huna_eq : st'.una = st.una := by rw [hst'_una, hadv_f]; rfl
            have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_irrefl st.una
            dsimp only at hso_eq
            rw [hso_eq, show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl, hlt_f]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hst'_nxt, huna_eq]
            exact ⟨hnxt_le, hheld⟩
      · simp only [sndStep, hcond1, Bool.false_eq_true, ↓reduceIte] at hst'_eq
        have hso_id : sentOctets a (pre ++ [.received r]) = sentOctets a pre := by
          dsimp only at hso_eq; rw [hso_eq]
          have huna_eq : st'.una = st.una := by
            rw [hst'_eq]; split <;> rfl
          have hlt_f : lt32 st.una st'.una = false := by rw [huna_eq]; exact lt32_irrefl st.una
          simp only [show sndState a pre = st from rfl, show sndState a (pre ++ [.received r]) = st' from rfl,
            hlt_f, Bool.false_eq_true, ↓reduceIte]
        have hst'_iss : st'.iss = st.iss := by rw [hst'_eq]; split <;> rfl
        have hst'_una : st'.una = st.una := by rw [hst'_eq]; split <;> rfl
        have hst'_nxt : st'.nxt = st.nxt := by rw [hst'_eq]; split <;> rfl
        have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_eq]; split <;> rfl
        have hos_id : ourSyns (pre ++ [.received r]) = ourSyns pre := by
          unfold ourSyns txs; rw [List.filterMap_append]; simp [Event.tx?]
        unfold SndOctetsInv
        dsimp only
        rw [show sndState a (pre ++ [.received r]) = st' from rfl, hso_id, hfin_id, hst'_iss, hst'_una, hst'_nxt, hst'_sa]
        refine ⟨?_, ?_, fun h => hps_mono (hsyn_ps h),
          fun f hf => ⟨(hfin_nxt f hf).1, (hfin_nxt f hf).2.1, hps_mono (hfin_nxt f hf).2.2⟩, ?_, hsome⟩
        · intro hni
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnone hni
          refine ⟨h1, h2, ?_, h4, by rw [hos_id]; exact h5, fun hend' hpa' => ?_⟩
          · rw [hst'_eq]; simp [hni, h3]
          · have hpa_pre : pendingAbort a pre = false := by
              by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
            have hrc_pre : awaitingRstClose pre = false := by
              by_contra hc; have ⟨_, htx⟩ := hev_ok.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases htx
            have hend_step : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen) = false := by
              rw [ended_snoc] at hend'; cases h : (r.d.action == .reset || r.d.action == .toListen || r.d.action == .reopen)
              · rfl
              · simp [h] at hend'
            have how' : owedReplies a (pre ++ [.received r]) =
                match demandedReply a pre r with
                | some rep => if r.d.action == .rstClose then [rep] else owedReplies a pre ++ [rep]
                | none => owedReplies a pre := by
              rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep; simp [hend_step]; rfl
            rcases h6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, _⟩ | ⟨rsts, tail, hall_rst, how0⟩
            · by_cases hact : r.d.action = .process
              · have hsyn_r := isSyn_of_process_of_peerSyn_none hev_ok (by rw [hps0]; simp) hact
                have hph0 : phase a pre = .start := by
                  unfold phase established
                  have hps_f : (peerSyn pre).isSome = false := hps0
                  simp [hps_f, h5]
                have hdem : demandedReply a pre r = some .synAck := by
                  unfold demandedReply; rw [hact, hph0]
                have hnr : (r.d.action == .rstClose) = false := by rw [hact]; rfl
                right; right; refine ⟨owedReplies a pre, [], hall_rst, ?_⟩
                rw [how', hdem, hnr]; rfl
              · have hps_same : (peerSyn (pre ++ [.received r])).isSome = false := by
                  unfold peerSyn rxs at hps0 ⊢
                  rw [List.filterMap_append, List.find?_append]
                  cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
                  | some _ => rw [h0] at hps0; cases hps0
                  | none =>
                    have hne : (r.d.action == .process) = false := beq_false_of_ne hact
                    simp [Event.rx?, hne]
                have hact_or : r.d.action = .dropSilent ∨ r.d.action = .replyRst := by
                  have hph0 : phase a pre = .start := by unfold phase established; simp [hps0, h5]
                  have hro := hev_ok.2.2.2.2.2.2
                  have h1 := hro.2.2.2.2.2.2.2.1
                  by_cases hd : (discardsSyn r.arrival || (r.seg.header.flags.syn && net.localGroup)) = true
                  · simp only [hd, ↓reduceIte] at h1; exact Or.inl h1
                  · simp only [hd, Bool.false_eq_true, ↓reduceIte] at h1
                    unfold ActionOk at h1
                    rw [hph0] at h1
                    simp only [bne_self_eq_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1
                    split_ifs at h1
                    · exact Or.inl h1
                    · exact Or.inr h1
                    · exact Or.inl h1
                    · exact False.elim (hact h1)
                    · exact Or.inl h1
                left; refine ⟨hps_same, fun q hq => ?_⟩
                rcases hact_or with hds | hrr
                · have hdem : demandedReply a pre r = none := by unfold demandedReply; rw [hds]
                  rw [how', hdem] at hq
                  exact hall_rst q hq
                · have hdem : demandedReply a pre r = some (.rst r.seg) := by unfold demandedReply; rw [hrr]
                  have hnr : (r.d.action == .rstClose) = false := by rw [hrr]; rfl
                  rw [how', hdem, hnr] at hq
                  simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hq
                  rcases hq with hq0 | rfl
                  · exact hall_rst q hq0
                  · exact ⟨r.seg, rfl⟩
            · rw [hrc_pre] at hrc0; cases hrc0
            · rw [how', how0]
              cases hdem : demandedReply a pre r with
              | none => right; right; exact ⟨rsts, tail, hall_rst, rfl⟩
              | some rep =>
                by_cases hrc : (r.d.action == .rstClose) = true
                · right; left
                  have hrc_eq : r.d.action = .rstClose := beq_iff_eq.mp hrc
                  have hrep_eq : rep = .rst r.seg := by
                    unfold demandedReply at hdem; rw [hrc_eq] at hdem; exact (Option.some.inj hdem).symm
                  refine ⟨?_, r.seg, by simp [hrc, hrep_eq]⟩
                  unfold awaitingRstClose lastRxTx
                  rw [List.filter_append]
                  simp [hrc_eq]
                · right; right; exact ⟨rsts, tail ++ [rep], hall_rst, by simp [hrc, List.append_assoc]⟩
        · intro iss hiss
          refine ⟨(hiss_eq iss hiss).1, fun hnw => (hiss_eq iss hiss).2 ?_⟩
          rw [hst'_eq] at hnw; split at hnw
          · cases hnw
          · exact hnw
        · intro w1 w2 w hw
          rw [hst'_eq] at hw; split at hw
          · simp only [Option.some.injEq, Prod.mk.injEq] at hw; rw [← hw.2.2]; exact hpw0_le
          · exact hwnd_le w1 w2 w hw
    | sent t =>
      have hps_id : peerSyn (pre ++ [.sent t]) = peerSyn pre := by
        unfold peerSyn rxs; rw [List.filterMap_append]; simp [Event.rx?]
      have hso_eq := sentOctets_snoc a pre (.sent t)
      have hsok := hev_ok.2.2.2.2.2.2
      have hsr := hsok.2.1
      have hdlen : t.seg.data.length ≤ 65535 := decode_data_length_le hsok.1
      by_cases hskip : (t.seg.header.flags.rst || keepAliveForm st t.seg) = true
      · have hst_id : st' = st := by rw [hst'_eq]; simp [sndStep, hskip]
        have hso_id : sentOctets a (pre ++ [.sent t]) = sentOctets a pre := by
          rw [hso_eq]; simp [show sndState a pre = st from rfl, hskip]
        have hfin_id : ourFinSeq (pre ++ [.sent t]) = ourFinSeq pre := by
          rw [hfin'_eq]
          cases hof : ourFinSeq pre with
          | some f => rfl
          | none =>
            rcases Bool.or_eq_true _ _ |>.mp hskip with hrst | hka
            · simp [hrst]
            · unfold keepAliveForm at hka
              have hnf : t.seg.header.flags.fin = false := by
                simp only [Bool.and_eq_true, Bool.not_eq_true'] at hka
                exact hka.1.1.1.1.2
              simp [hnf]
        unfold SndOctetsInv; dsimp only
        rw [show sndState a (pre ++ [.sent t]) = st from hst_id, hso_id, hps_id, hfin_id]
        refine ⟨fun hni => ?_, hiss_eq, hsyn_ps, hfin_nxt, hwnd_le, hsome⟩
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hnone hni
        have hrst_t : t.seg.header.flags.rst = true := by
          rcases Bool.or_eq_true _ _ |>.mp hskip with hr | hka
          · exact hr
          · unfold keepAliveForm at hka; rw [a2] at hka; simp at hka
        have hsyn_f : t.seg.header.flags.syn = false := by
          have hor := hsr.2.2.1
          cases how0 : owedReplies a pre with
          | nil => rw [how0] at hor; exact (hor hrst_t).2.2.2
          | cons rep rest =>
            rw [how0] at hor
            rcases hor with hrep | hab
            · cases rep with
              | ack _ => unfold TcpProtoSpec.ReplyOk at hrep; exact hrep.2.1
              | ackData => unfold TcpProtoSpec.ReplyOk at hrep; exact hrep.2.1
              | synAck => unfold TcpProtoSpec.ReplyOk at hrep; rw [hrst_t] at hrep; cases hrep.2.2.1
              | rst o => exact hrep.2.2.2.2.1
            · rcases hab with ⟨_, hany⟩ | hab2
              · obtain ⟨q, _, hq⟩ := List.any_eq_true.mp hany
                cases q with
                | rst orig => simp only [decide_eq_true_eq] at hq; exact hq.2.2.2.2.1
                | ack _ | ackData | synAck => simp at hq
              · exact hab2.2.2.2.2
        have hos_id : ourSyns (pre ++ [.sent t]) = [] := by
          unfold ourSyns txs; rw [List.filterMap_append, List.map_append, List.filter_append]
          have : ourSyns pre = [] := a5
          unfold ourSyns txs at this
          rw [this]; simp [Event.tx?, Segment.isSyn, hsyn_f]
        refine ⟨a1, a2, a3, a4, hos_id, fun hend' hpa' => ?_⟩
        have hpa_pre : pendingAbort a pre = false := by
          by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
        have hany_rst : (owedReplies a pre).any (fun q =>
            match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
          unfold pendingAbort at hpa'
          rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton,
              List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)] at hpa'
          simp only [List.dropLast_singleton, List.append_nil, hrst_t, Bool.true_and,
            Bool.not_eq_false'] at hpa'
          exact hpa'
        have hrem_mem : ∀ (xs : List Reply),
            xs.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true →
            ∃ o', removeAnsweredRst t.seg xs = some o' ∧ ∀ q ∈ o', q ∈ xs := by
          intro xs
          induction xs with
          | nil => intro h; simp at h
          | cons hd tl ih_r =>
            intro h
            cases hd with
            | rst orig =>
              unfold removeAnsweredRst
              by_cases hok : RstFormOk orig t.seg
              · exact ⟨tl, by simp [hok], fun q hq => List.mem_cons_of_mem _ hq⟩
              · simp only [hok, ↓reduceIte]
                have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
                  simp only [List.any_cons, decide_eq_false hok, Bool.false_or] at h; exact h
                obtain ⟨o', ho', hsub⟩ := ih_r htl
                exact ⟨.rst orig :: o', by rw [ho']; rfl, fun q hq => by
                  rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
            | ack _ | ackData | synAck =>
              unfold removeAnsweredRst
              have htl : tl.any (fun q => match q with | .rst orig => decide (RstFormOk orig t.seg) | _ => false) = true := by
                simp only [List.any_cons, Bool.false_or] at h; exact h
              obtain ⟨o', ho', hsub⟩ := ih_r htl
              exact ⟨_ :: o', by rw [ho']; rfl, fun q hq => by
                rcases List.mem_cons.mp hq with rfl | hq'; exact List.mem_cons_self; exact List.mem_cons_of_mem _ (hsub q hq')⟩
        obtain ⟨o', ho', hsub⟩ := hrem_mem (owedReplies a pre) hany_rst
        have how'_eq : owedReplies a (pre ++ [.sent t]) = o' := by
          rw [owedReplies_snoc]; unfold TcpProtoSpec.owedStep
          cases h0 : owedReplies a pre with
          | nil => rw [h0] at hany_rst; simp at hany_rst
          | cons r rest =>
            rw [h0] at ho'
            cases hr_ack : r.isAck <;> simp [hr_ack, hrst_t, ho']
        rcases a6 hev_ok.2.1 hpa_pre with ⟨hps0, hall_rst⟩ | ⟨hrc0, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
        · left; exact ⟨hps0, fun q hq => hall_rst q (hsub q (how'_eq ▸ hq))⟩
        · rw [ended_snoc, hrc0] at hend'; simp at hend'
        · right; right
          have hrem_split : ∀ (rs : List Reply),
              (∀ q ∈ rs, ∃ o, q = .rst o) →
              ∀ o0, removeAnsweredRst t.seg (rs ++ .synAck :: tail) = some o0 →
              ∃ rs' tail', (∀ q ∈ rs', ∃ o, q = .rst o) ∧ o0 = rs' ++ .synAck :: tail' := by
            intro rs
            induction rs with
            | nil =>
              intro _ o0 h0
              simp only [List.nil_append, removeAnsweredRst] at h0
              cases h1 : removeAnsweredRst t.seg tail with
              | none => rw [h1] at h0; cases h0
              | some tl' =>
                rw [h1] at h0; cases h0
                exact ⟨[], tl', (fun _ h => by cases h), rfl⟩
            | cons hd tl ih_rs =>
              intro hall o0 h0
              obtain ⟨orig, rfl⟩ := hall hd List.mem_cons_self
              have hall_tl : ∀ q ∈ tl, ∃ o, q = .rst o := fun q hq => hall q (List.mem_cons_of_mem _ hq)
              simp only [List.cons_append, removeAnsweredRst] at h0
              by_cases hok : RstFormOk orig t.seg
              · simp only [hok, ↓reduceIte, Option.some.injEq] at h0
                exact ⟨tl, tail, hall_tl, h0.symm⟩
              · simp only [hok, ↓reduceIte] at h0
                cases h1 : removeAnsweredRst t.seg (tl ++ .synAck :: tail) with
                | none => rw [h1] at h0; cases h0
                | some o1 =>
                  rw [h1] at h0; cases h0
                  obtain ⟨rs', tail', hall', heq'⟩ := ih_rs hall_tl o1 h1
                  refine ⟨.rst orig :: rs', tail', ?_, by simp [heq']⟩
                  intro q hq; rcases List.mem_cons.mp hq with rfl | hq'
                  · exact ⟨orig, rfl⟩
                  · exact hall' q hq'
          rw [how0] at ho'
          obtain ⟨rs', tail', hall', heq'⟩ := hrem_split rsts hall_rst o' ho'
          exact ⟨rs', tail', hall', how'_eq.trans heq'⟩
      · have hskip_f : (t.seg.header.flags.rst || keepAliveForm st t.seg) = false :=
          Bool.eq_false_iff.mpr hskip
        have hrst_f : t.seg.header.flags.rst = false := (Bool.or_eq_false_iff.mp hskip_f).1
        have hka_f : keepAliveForm st t.seg = false := (Bool.or_eq_false_iff.mp hskip_f).2
        have hseq_ok := hsr.1
        unfold SendSequenceOk at hseq_ok
        simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hseq_ok
        obtain ⟨hsyn_nofin, hdata_ok, hfin_ok⟩ := hseq_ok hrst_f
        have hdw := hsr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        unfold DataWindowOk at hdw
        simp only [show sndState a pre = st from rfl, hka_f, Bool.false_eq_true, ↓reduceIte] at hdw
        have hdw' := hdw hrst_f
        have hseg_len_eq : t.seg.segLen =
            t.seg.data.length + (if t.seg.header.flags.syn then 1 else 0) +
              (if t.seg.header.flags.fin then 1 else 0) := by
          unfold Segment.segLen; omega
        have hseg_len_le : t.seg.segLen ≤ 65537 := by
          rw [hseg_len_eq]; cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;> simp <;> omega
        set e_seg : UInt32 := t.seg.header.seq + UInt32.ofNat t.seg.segLen
        set e_data : UInt32 := t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length
        have he_seg_data : e_seg = e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) := by
          dsimp only [e_seg, e_data]
          unfold Segment.firstDataSeq
          rw [hseg_len_eq]
          have h1nat : (1 : UInt32).toNat = 1 := rfl
          cases t.seg.header.flags.syn <;> cases t.seg.header.flags.fin <;>
            (apply u32_eq_of_toNat_eq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero,
              u32_add_toNat, u32_ofNat_toNat, h1nat]; omega)
        -- Helper: folding `sentOctets` preserves the per-octet bound whenever `e_data` is in range
        have hfold_ok : ∀ (una' nxt' : UInt32) (inside : Bool) (hs0 : List SentOctet),
            (nxt' - una').toNat ≤ 1073725442 →
            (∀ h ∈ hs0, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
            (0 < t.seg.data.length →
              (∀ i < t.seg.data.length,
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                hs0.any (fun h => h.seq == y) = true ∨
                (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat))) →
            (0 < t.seg.data.length → le32 e_data nxt' = true) →
            ∀ h ∈ (List.range t.seg.data.length).foldl (fun hs i =>
              let y := t.seg.firstDataSeq + UInt32.ofNat i
              if hs.any (fun h => h.seq == y) then
                hs.map (fun h => if h.seq == y then
                  { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
                  else h)
              else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                            count := 1, originalInWindow := inside, keepUntil := e_data }]) hs0,
              1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
              1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
          intro una' nxt' inside hs0 hnxt'_b hhs0 hmem_or hed_le
          have hstep : ∀ (xs : List Nat), (∀ i ∈ xs, i < t.seg.data.length) →
              ∀ (hs : List SentOctet), (∀ h ∈ hs, 1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat) →
              (∀ i < t.seg.data.length,
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                hs.any (fun h => h.seq == y) = true ∨
                (1 ≤ (e_data - una').toNat ∧ (e_data - una').toNat ≤ (nxt' - una').toNat)) →
              ∀ h ∈ xs.foldl (fun hs i =>
                let y := t.seg.firstDataSeq + UInt32.ofNat i
                if hs.any (fun h => h.seq == y) then
                  hs.map (fun h => if h.seq == y then
                    { h with count := h.count + 1, keepUntil := if lt32 h.keepUntil e_data then e_data else h.keepUntil }
                    else h)
                else hs ++ [{ seq := y, value := t.seg.data.getD i 0,
                              count := 1, originalInWindow := inside, keepUntil := e_data }]) hs,
                1 ≤ (h.keepUntil - h.seq).toNat ∧ (h.keepUntil - h.seq).toNat ≤ 65535 ∧
                1 ≤ (h.keepUntil - una').toNat ∧ (h.keepUntil - una').toNat ≤ (nxt' - una').toNat := by
            intro xs
            induction xs with
            | nil => intro _ hs hinv _ h hh; exact hinv h hh
            | cons i rest ihx =>
              intro hxs hs hinv hor
              have hi : i < t.seg.data.length := hxs i List.mem_cons_self
              have hpos : 0 < t.seg.data.length := by omega
              simp only [List.foldl_cons]
              apply ihx (fun j hj => hxs j (List.mem_cons_of_mem _ hj))
              · intro h hh
                by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                · simp only [hany, ↓reduceIte, List.mem_map] at hh
                  obtain ⟨h0, hh0, rfl⟩ := hh
                  obtain ⟨a1, a2, a3, a4⟩ := hinv h0 hh0
                  by_cases heq : (h0.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                  · simp only [heq, ↓reduceIte]
                    have hseq_eq : h0.seq = t.seg.firstDataSeq + UInt32.ofNat i := beq_iff_eq.mp heq
                    by_cases hlt : lt32 h0.keepUntil e_data = true
                    · simp only [hlt, ↓reduceIte]
                      have hed_seq : (e_data - h0.seq).toNat = t.seg.data.length - i := by
                        rw [hseq_eq]
                        have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                            UInt32.ofNat (t.seg.data.length - i) := by
                          dsimp only [e_data]
                          have hadd : t.seg.data.length = i + (t.seg.data.length - i) := by omega
                          have h1 : UInt32.ofNat t.seg.data.length =
                              UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                            apply u32_eq_of_toNat_eq
                            rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                            omega
                          rw [h1, ← u32_add_assoc]
                          exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                        rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                      have hlt_k := (lt32_iff h0.keepUntil e_data).mp hlt
                      have hle_ed := (le32_iff e_data nxt').mp (hed_le hpos)
                      have hsp1 := u32_sub_add_split una' h0.keepUntil e_data
                      have hsp2 := u32_sub_add_split una' e_data nxt'
                      have hsp3 := u32_sub_add_split h0.keepUntil e_data nxt'
                      have hsp4 := u32_sub_add_split una' h0.keepUntil nxt'
                      have hlt_kn : (nxt' - h0.keepUntil).toNat < 4294967296 := (nxt' - h0.keepUntil).toBitVec.isLt
                      have hlt_eu : (e_data - una').toNat < 4294967296 := (e_data - una').toBitVec.isLt
                      have hkn_eq : (nxt' - h0.keepUntil).toNat = (nxt' - una').toNat - (h0.keepUntil - una').toNat := by omega
                      have heu_le : (e_data - h0.keepUntil).toNat ≤ (nxt' - h0.keepUntil).toNat := by omega
                      have heu_eq : (e_data - una').toNat = (e_data - h0.keepUntil).toNat + (h0.keepUntil - una').toNat := by omega
                      exact ⟨by omega, by omega, by omega, by omega⟩
                    · simp only [hlt, ↓reduceIte]
                      exact ⟨a1, a2, a3, a4⟩
                  · simp only [heq, Bool.false_eq_true, ↓reduceIte]
                    exact ⟨a1, a2, a3, a4⟩
                · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.mem_append, List.mem_singleton] at hh
                  rcases hh with hh0 | rfl
                  · exact hinv h hh0
                  · have hed_b := (hor i hi).resolve_left hany
                    have hed_seq : (e_data - (t.seg.firstDataSeq + UInt32.ofNat i)).toNat = t.seg.data.length - i := by
                      have hsub : e_data - (t.seg.firstDataSeq + UInt32.ofNat i) =
                          UInt32.ofNat (t.seg.data.length - i) := by
                        dsimp only [e_data]
                        have h1 : UInt32.ofNat t.seg.data.length =
                            UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                          apply u32_eq_of_toNat_eq
                          rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                          omega
                        rw [h1, ← u32_add_assoc]
                        exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                      rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                    dsimp only; rw [hed_seq]
                    exact ⟨by omega, by omega, hed_b.1, hed_b.2⟩
              · intro j hj
                rcases hor j hj with hpre_any | hed_b
                · left
                  obtain ⟨h0, hh0, hseq0⟩ := List.any_eq_true.mp hpre_any
                  by_cases hany : hs.any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
                  · simp only [hany, ↓reduceIte, List.any_eq_true, List.mem_map]
                    refine ⟨_, ⟨h0, hh0, rfl⟩, ?_⟩
                    split <;> exact hseq0
                  · simp only [hany, Bool.false_eq_true, ↓reduceIte, List.any_eq_true, List.mem_append]
                    exact ⟨h0, Or.inl hh0, hseq0⟩
                · exact Or.inr hed_b
          exact hstep (List.range t.seg.data.length) (fun i hi => List.mem_range.mp hi) hs0 hhs0
            (fun i hi => by
              have hpos : 0 < t.seg.data.length := by omega
              exact hmem_or hpos i hi)
        cases hiss : st.iss with
        | none =>
          obtain ⟨hso0, hsa0, hwnd0, hfin0, hos0, how_st⟩ := hnone hiss
          -- Since `st.iss = none` and `rst = false`, `t.seg.header.flags.syn` MUST be true!
          have hsyn_t : t.seg.header.flags.syn = true := by
            by_cases hsy : t.seg.header.flags.syn = true
            · exact hsy
            · exfalso
              have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
              have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
              have hps_t : (peerSyn pre).isSome = true := by
                unfold synced phase established at hsync
                rw [show sndState a pre = st from rfl, hsa0, hfin0, hos0] at hsync
                cases hps1 : (peerSyn pre).isSome <;> simp [hps1] at hsync ⊢
              have hpa_pre : pendingAbort a pre = false := by
                by_contra hc; have ⟨_, hcl⟩ := hev_ok.2.2.2.1 (Bool.eq_true_of_not_eq_false hc); cases hcl
              rcases how_st hev_ok.2.1 hpa_pre with ⟨hps_f, _⟩ | ⟨_, o, how0⟩ | ⟨rsts, tail, hall_rst, how0⟩
              · rw [hps_t] at hps_f; cases hps_f
              · have hor := hsr.2.2.1; rw [how0] at hor
                rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
                · rw [hrst_f] at h1; cases h1
                · rw [hrst_f] at h1; cases h1
              · have hor := hsr.2.2.1; rw [how0] at hor
                cases rsts with
                | nil =>
                  simp only [List.nil_append] at hor
                  rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                  · unfold TcpProtoSpec.ReplyOk at hrep; rw [hsy_f] at hrep; cases hrep.1
                  · rw [hrst_f] at h1; cases h1
                  · rw [hrst_f] at h1; cases h1
                | cons hd tl =>
                  obtain ⟨orig, rfl⟩ := hall_rst hd List.mem_cons_self
                  simp only [List.cons_append] at hor
                  rcases hor with hrep | ⟨h1, _⟩ | ⟨h1, _⟩
                  · unfold TcpProtoSpec.ReplyOk RstFormOk at hrep; rw [hrst_f] at hrep; cases hrep.2.2.2.1
                  · rw [hrst_f] at h1; cases h1
                  · rw [hrst_f] at h1; cases h1
          have hnofin : t.seg.header.flags.fin = false := hsyn_nofin hsyn_t
          have hfin'_none : ourFinSeq (pre ++ [.sent t]) = none := by
            rw [hfin'_eq, hfin0]; simp [hnofin]
          have hst'_val : st' = { st with iss := some t.seg.header.seq, nxt := e_seg, una := t.seg.header.seq } := by
            rw [hst'_eq]; simp [sndStep, hskip_f, hiss, Segment.isSyn, hsyn_t, e_seg]
          have hnxt_sub : (e_seg - t.seg.header.seq).toNat = t.seg.segLen := by
            dsimp only [e_seg]
            rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
          have he_data_eq : e_data = e_seg := by
            rw [he_seg_data, hnofin]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]
            exact (u32_add_zero e_data).symm
          unfold SndOctetsInv; dsimp only
          rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hst'_val, hps_id, hfin'_none]
          refine ⟨(fun h => by cases h),
            (fun iss' h => ⟨(fun _ => ⟨(by obtain rfl := Option.some.inj h; rfl), (by rw [hnxt_sub, hseg_len_eq, hsyn_t]; simp; omega)⟩),
              (fun _ => by obtain rfl := Option.some.inj h; rfl)⟩),
            (fun h => by rw [hsa0] at h; cases h),
            (fun _ h => by cases h),
            (fun _ _ _ h => by rw [hwnd0] at h; cases h),
            (fun _ => ⟨(by rw [hnxt_sub]; omega), ?_⟩)⟩
          dsimp only at hso_eq
          rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hfold_ok t.seg.header.seq e_seg _ (sentOctets a pre) (by rw [hnxt_sub]; omega)
            (fun h hh => by rw [hso0] at hh; cases hh)
          · intro hpos _ _
            right
            rw [he_data_eq, hnxt_sub]
            exact ⟨by rw [hseg_len_eq]; omega, le_rfl⟩
          · intro _
            rw [he_data_eq]
            exact (le32_iff _ _).mpr (by simp)
        | some iss =>
          have hiss_some : st.iss.isSome = true := by rw [hiss]; rfl
          obtain ⟨hnxt_le, hheld⟩ := hsome hiss_some
          have hst'_val : st' = { st with nxt := if lt32 st.nxt e_seg then e_seg else st.nxt } := by
            rw [hst'_eq]; simp [sndStep, hskip_f, hiss, e_seg]
          have hst'_iss : st'.iss = some iss := by rw [hst'_val, hiss]
          have hst'_una : st'.una = st.una := by rw [hst'_val]
          have hst'_wnd : st'.wnd = st.wnd := by rw [hst'_val]
          have hst'_sa : st'.synAcked = st.synAcked := by rw [hst'_val]
          have hst'_nxt : st'.nxt = if lt32 st.nxt e_seg then e_seg else st.nxt := by rw [hst'_val]
          -- Helper: bound on `(st'.nxt - st.una).toNat` and `ourFinSeq` preservation
          have hmain_nxt :
              (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) ∧
              (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
              (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
              (0 < t.seg.data.length →
                le32 e_data st'.nxt = true ∧
                (∀ i < t.seg.data.length,
                  let y := t.seg.firstDataSeq + UInt32.ofNat i
                  (sentOctets a pre).any (fun h => h.seq == y) = true ∨
                  (1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ (st'.nxt - st.una).toNat))) := by
            -- First bound `(e_data - st.una)` when `0 < t.seg.data.length`
            have he_data_bound : 0 < t.seg.data.length →
                (e_data - st.una).toNat ≤ max (st.nxt - st.una).toNat 1073725441 ∨
                (∃ h ∈ sentOctets a pre, h.seq = t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) := by
              intro hpos
              have hlast_ok := hdw' (t.seg.data.length - 1) (by omega)
              set y_last := t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)
              have hed_last : e_data = y_last + 1 := by
                dsimp only [e_data, y_last]
                have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                  apply u32_eq_of_toNat_eq
                  rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                rw [h1, u32_add_assoc]
              cases hpw : peerAckWindow a pre with
              | none =>
                rw [hpw] at hlast_ok
                have hsyn_t : t.seg.header.flags.syn = true := hlast_ok
                have hwnd_none : st.wnd = none := by
                  unfold peerAckWindow at hpw
                  rw [show sndState a pre = st from rfl] at hpw
                  cases hw0 : st.wnd with
                  | none => rfl
                  | some _ => rw [hw0] at hpw; cases hpw
                have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
                have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
                have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
                  dsimp only [e_data]; unfold Segment.firstDataSeq
                  simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
                  have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss =
                      UInt32.ofNat (1 + t.seg.data.length) := by
                    have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                    rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                  rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                left; omega
              | some pw =>
                rw [hpw] at hlast_ok
                unfold peerAckWindow at hpw
                rw [show sndState a pre = st from rfl] at hpw
                cases hw0 : st.wnd with
                | none => rw [hw0] at hpw; cases hpw
                | some w3 =>
                  rw [hw0] at hpw
                  simp only [Option.map_some, Option.some.injEq] at hpw
                  subst hpw
                  have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
                  rcases hlast_ok with h1 | ⟨h1, h2⟩ | ⟨hsb, _, _⟩
                  · left
                    have : (e_data - st.una).toNat = (y_last - st.una).toNat + 1 := by
                      rw [hed_last]
                      have hsp : (y_last + 1 - st.una).toNat = ((y_last - st.una).toNat + 1) % 4294967296 := by
                        rw [u32_add_sub_assoc, u32_add_toNat]; rfl
                      rw [hsp, Nat.mod_eq_of_lt (by omega)]
                    omega
                  · left
                    have : (e_data - st.una).toNat = 1 := by
                      rw [hed_last, u32_add_sub_assoc, u32_add_toNat, h2]; rfl
                    omega
                  · right
                    unfold sentBefore at hsb
                    obtain ⟨h, hh, heq⟩ := List.any_eq_true.mp hsb
                    exact ⟨h, hh, beq_iff_eq.mp heq⟩
            -- Notice `y_last = h.seq` also implies `(e_data - st.una)` is either `≤ st.nxt - st.una` or wrapped near `2^32`!
            have he_seg_ok : (st'.nxt - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) ∧
                (st.nxt - st.una).toNat ≤ (st'.nxt - st.una).toNat ∧
                (∀ f, ourFinSeq (pre ++ [.sent t]) = some f → st'.nxt = f + 1) := by
              -- Split on whether `ourFinSeq pre` was already `some f`
              cases hof : ourFinSeq pre with
              | some f =>
                have hfin'_same : ourFinSeq (pre ++ [.sent t]) = some f := by rw [hfin'_eq, hof]
                have hnxt_f : st.nxt = f + 1 := (hfin_nxt f hof).2.1
                have hps_f : (peerSyn pre).isSome = true := (hfin_nxt f hof).2.2
                -- `st.nxt` CANNOT advance when `ourFinSeq pre = some f`!
                have hnot_lt : lt32 st.nxt e_seg = false := by
                  by_cases hft : t.seg.header.flags.fin = true
                  · have hfeq : finSeqOf t.seg = f := by
                      have := hfin_ok hft; rw [hof] at this; exact this
                    have he_eq : e_seg = f + 1 := by
                      dsimp only [e_seg]; rw [← hfeq]; unfold finSeqOf
                      have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                      show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                      omega
                    rw [hnxt_f, he_eq]; exact lt32_irrefl _
                  · have hft_f : t.seg.header.flags.fin = false := Bool.eq_false_iff.mpr hft
                    by_cases hpos : 0 < t.seg.data.length
                    · have hlast := (hdata_ok (t.seg.data.length - 1) (by omega)).2 f hof
                      have he_eq : e_seg = (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) + 1 := by
                        rw [he_seg_data, hft_f]
                        simp only [Bool.false_eq_true, ↓reduceIte, e_data, show UInt32.ofNat 0 = 0 from rfl, u32_add_zero]
                        have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                          apply u32_eq_of_toNat_eq
                          rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                        rw [h1, u32_add_assoc]
                      rw [hnxt_f, he_eq]
                      have hlt_f := (lt32_iff _ _).mp hlast
                      have hdiff : (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) + 1 - (f + 1)).toNat =
                          (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1) - f).toNat := by
                        rw [u32_add_sub_add_right]
                      rw [Bool.eq_false_iff]; intro hc
                      have hlt_c := (lt32_iff _ _).mp hc
                      rw [hdiff] at hlt_c
                      have hsum := u32_sub_add_split f (t.seg.firstDataSeq + UInt32.ofNat (t.seg.data.length - 1)) f
                      have h0 : (f - f).toNat = 0 := by simp
                      rw [h0] at hsum; omega
                    · have hd0 : t.seg.data.length = 0 := by omega
                      by_cases hsy : t.seg.header.flags.syn = true
                      · by_cases hack : t.seg.header.flags.ack = true
                        · have hnsa : st.synAcked = false := (hsr.2.2.2.2.2.1 hsy hack).2.1
                          have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                          have hnxt_pos : 1 ≤ (st.nxt - iss).toNat := by
                            rw [← huna_iss]; exact ((hiss_eq iss hiss).1 hnsa).2
                          have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                          have he_eq : e_seg = iss + 1 := by
                            dsimp only [e_seg]; rw [hseq_iss, hseg_len_eq, hd0, hsy, hft_f]; simp
                          rw [he_eq, Bool.eq_false_iff]; intro hc
                          have hlt_c := (lt32_iff _ _).mp hc
                          have hsp := u32_sub_add_split iss st.nxt (iss + 1)
                          have h1 : (iss + 1 - iss).toNat = 1 := by
                            rw [u32_add_sub_cancel_left]; rfl
                          have hnxt_b : (st.nxt - iss).toNat ≤ 1073725442 := by
                            rw [← huna_iss]; cases hof0 : (ourFinSeq pre).isSome <;> simp [hof0] at hnxt_le <;> omega
                          rw [h1] at hsp; omega
                        · exfalso
                          have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                          unfold phase at hph
                          rcases hph with hph | hph <;>
                            (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps_f, hof1] at hph)
                      · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                        have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        have he_eq : e_seg = t.seg.header.seq := by
                          dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft_f]; simp
                        rw [he_eq, Bool.eq_false_iff]; intro hc
                        have h1 := (lt32_iff st.nxt t.seg.header.seq).mp hc
                        have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                        have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                        have h0 : (st.nxt - st.nxt).toNat = 0 := by simp
                        rw [h0] at hsp; omega
                have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, hnot_lt]; rfl
                rw [hnxt_eq, hfin'_same]
                exact ⟨by simpa [hof] using hnxt_le, le_rfl, fun f' hf' => by obtain rfl := Option.some.inj hf'; exact hnxt_f⟩
              | none =>
                have hnxt_le0 : (st.nxt - st.una).toNat ≤ 1073725441 := by simpa [hof] using hnxt_le
                by_cases hlt : lt32 st.nxt e_seg = true
                · have hnxt_eq : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
                  have hlt_v := (lt32_iff st.nxt e_seg).mp hlt
                  -- Bound `(e_seg - st.una).toNat`
                  have he_seg_b : (e_seg - st.una).toNat ≤ 1073725441 + (if (ourFinSeq (pre ++ [.sent t])).isSome then 1 else 0) := by
                    by_cases hpos : 0 < t.seg.data.length
                    · rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
                      · have hfin_add : (e_seg - st.una).toNat ≤ (e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0) := by
                          rw [he_seg_data]
                          have hsp : (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0) - st.una).toNat =
                              ((e_data - st.una).toNat + (if t.seg.header.flags.fin then 1 else 0)) % 4294967296 := by
                            rw [u32_add_sub_assoc, u32_add_toNat, u32_ofNat_toNat]
                            cases t.seg.header.flags.fin <;> simp
                          rw [hsp, Nat.mod_eq_of_lt (by cases t.seg.header.flags.fin <;> simp <;> omega)]
                        cases hft : t.seg.header.flags.fin
                        · simp only [hft, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hfin_add
                          omega
                        · have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          simp only [hft, ↓reduceIte] at hfin_add
                          omega
                      · -- `y_last = h0.seq` for `h0 ∈ sentOctets a pre`
                        obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
                        have hed_last : e_data = h0.seq + 1 := by
                          rw [hseq0]; dsimp only [e_data]
                          have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                            apply u32_eq_of_toNat_eq
                            rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                          rw [h1, u32_add_assoc]
                        -- `(h0.keepUntil - h0.seq) ≥ 1`, so `e_data = h0.seq + 1` satisfies `le32 e_data h0.keepUntil`!
                        have hle_ed_nxt : le32 e_data st.nxt = true := by
                          rw [le32_iff, hed_last]
                          have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
                          have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
                          have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
                          have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                          have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
                          have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
                          rw [h1] at hsp3
                          have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
                          have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
                          omega
                        cases hft : t.seg.header.flags.fin with
                        | false =>
                          exfalso
                          have he_eq : e_seg = e_data := by
                            rw [he_seg_data, hft]; simp only [Bool.false_eq_true, ↓reduceIte, show UInt32.ofNat 0 = 0 from rfl]; exact u32_add_zero _
                          rw [he_eq] at hlt_v
                          have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                          have hsp := u32_sub_add_split st.nxt e_data st.nxt
                          have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                          rw [h0'] at hsp; omega
                        | true =>
                          have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          have he_eq : e_seg = e_data + 1 := by rw [he_seg_data, hft]; simp
                          have h2 := (le32_iff e_data st.nxt).mp hle_ed_nxt
                          have hsp := u32_sub_add_split st.nxt e_data (e_data + 1)
                          have h1 : (e_data + 1 - e_data).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                          rw [he_eq] at hlt_v ⊢
                          have hsp2 := u32_sub_add_split st.una st.nxt (e_data + 1)
                          have hstep1 : (e_data + 1 - st.nxt).toNat = 1 := by
                            have hsp3 := u32_sub_add_split e_data st.nxt (e_data + 1)
                            rw [h1] at hsp3; omega
                          omega
                    · -- `t.seg.data.length = 0`
                      have hd0 : t.seg.data.length = 0 := by omega
                      by_cases hsy : t.seg.header.flags.syn = true
                      · have hnf : t.seg.header.flags.fin = false := hsyn_nofin hsy
                        have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsy iss hiss
                        have hnsa : st.synAcked = false := by
                          by_cases hack : t.seg.header.flags.ack = true
                          · exact (hsr.2.2.2.2.2.1 hsy hack).2.1
                          · have hph := hsr.2.2.2.2.1 hsy (Bool.eq_false_iff.mpr hack)
                            by_contra hsa
                            have hps := hsyn_ps (Bool.eq_true_of_not_eq_false hsa)
                            unfold phase at hph
                            rcases hph with hph | hph <;>
                              (cases h1 : established a pre <;> cases hof1 : (ourFinSeq pre).isSome <;> simp [h1, hps, hof1] at hph)
                        have huna_iss : st.una = iss := ((hiss_eq iss hiss).1 hnsa).1
                        have he_val : (e_seg - st.una).toNat = 1 := by
                          dsimp only [e_seg]; rw [hseq_iss, huna_iss, hseg_len_eq, hd0, hsy, hnf]
                          simp [u32_add_sub_cancel_left]
                        omega
                      · have hsy_f : t.seg.header.flags.syn = false := Bool.eq_false_iff.mpr hsy
                        have hle_seq := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        cases hft : t.seg.header.flags.fin with
                        | false =>
                          exfalso
                          have he_eq : e_seg = t.seg.header.seq := by
                            dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                          rw [he_eq] at hlt_v
                          have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                          have hsp := u32_sub_add_split st.nxt t.seg.header.seq st.nxt
                          have h0' : (st.nxt - st.nxt).toNat = 0 := by simp
                          rw [h0'] at hsp; omega
                        | true =>
                          have hof' : (ourFinSeq (pre ++ [.sent t])).isSome = true := by
                            rw [hfin'_eq, hof]; simp [hft, hrst_f]
                          simp only [hof', ↓reduceIte]
                          have he_eq : e_seg = t.seg.header.seq + 1 := by
                            dsimp only [e_seg]; rw [hseg_len_eq, hd0, hsy_f, hft]; simp
                          have h2 := (le32_iff t.seg.header.seq st.nxt).mp hle_seq
                          rw [he_eq] at hlt_v ⊢
                          have hsp2 := u32_sub_add_split st.una st.nxt (t.seg.header.seq + 1)
                          have hsp3 := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + 1)
                          have h1 : (t.seg.header.seq + 1 - t.seg.header.seq).toNat = 1 := by
                            rw [u32_add_sub_cancel_left]; rfl
                          rw [h1] at hsp3
                          omega
                  have hgrow : (st.nxt - st.una).toNat ≤ (e_seg - st.una).toNat := by
                    have hsp := u32_sub_add_split st.una st.nxt e_seg
                    omega
                  refine ⟨by rw [hnxt_eq]; exact he_seg_b, by rw [hnxt_eq]; exact hgrow, ?_⟩
                  intro f hf
                  rw [hfin'_eq, hof] at hf
                  cases hft : t.seg.header.flags.fin with
                  | false => simp [hft] at hf
                  | true =>
                    simp only [hft, hrst_f, Bool.not_false, Bool.and_self, ↓reduceIte, Option.some.injEq] at hf
                    rw [hnxt_eq, ← hf]
                    dsimp only [e_seg]; unfold finSeqOf
                    have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                    apply u32_eq_of_toNat_eq
                    rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                    show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                    omega
                · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
                  refine ⟨by rw [hnxt_eq]; omega, by rw [hnxt_eq], ?_⟩
                  intro f hf
                  rw [hfin'_eq, hof] at hf
                  cases hft : t.seg.header.flags.fin with
                  | false => simp [hft] at hf
                  | true =>
                    exfalso
                    have hle_f := hfin_ok hft
                    rw [hof] at hle_f
                    have he_eq : e_seg = finSeqOf t.seg + 1 := by
                      dsimp only [e_seg]; unfold finSeqOf
                      have hpos_len : 1 ≤ t.seg.segLen := by rw [hseg_len_eq, hft]; simp
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_add_toNat, u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]
                      show (_ + _ % 4294967296) % 4294967296 = ((_ + _ % 4294967296) % 4294967296 + 1) % 4294967296
                      omega
                    have h1 := (le32_iff st.nxt (finSeqOf t.seg)).mp hle_f
                    have hlt_e : lt32 st.nxt e_seg = true := by
                      rw [lt32_iff, he_eq, u32_add_sub_assoc, u32_add_toNat]
                      have hlt_b : (finSeqOf t.seg - st.nxt).toNat < 2147483647 := by
                        have hsy_f : t.seg.header.flags.syn = false := by
                          cases h : t.seg.header.flags.syn
                          · rfl
                          · have := hsyn_nofin h; rw [hft] at this; cases this
                        have hle_s := (le32_iff t.seg.header.seq st.nxt).mp (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).2.2.1
                        have hfseq : finSeqOf t.seg = t.seg.header.seq + UInt32.ofNat t.seg.data.length := by
                          unfold finSeqOf; rw [hseg_len_eq, hsy_f, hft]; simp
                        rw [hfseq]
                        have hsp := u32_sub_add_split t.seg.header.seq st.nxt (t.seg.header.seq + UInt32.ofNat t.seg.data.length)
                        rw [u32_add_sub_cancel_left, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)] at hsp
                        have hlt_sub : (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toNat < 4294967296 :=
                          (t.seg.header.seq + UInt32.ofNat t.seg.data.length - st.nxt).toBitVec.isLt
                        rw [hfseq] at h1
                        omega
                      have h1nat : (1 : UInt32).toNat = 1 := rfl
                      rw [h1nat, Nat.mod_eq_of_lt (by omega)]; omega
                    exact hlt hlt_e
            refine ⟨he_seg_ok.2.2, he_seg_ok.1, he_seg_ok.2.1, fun hpos => ?_⟩
            have hle_ed_eseg : le32 e_data e_seg = true := by
              rw [le32_iff, he_seg_data, u32_add_sub_cancel_left, u32_ofNat_toNat]
              cases t.seg.header.flags.fin <;> decide
            have hle_ed_nxt' : le32 e_data st'.nxt = true := by
              by_cases hlt : lt32 st.nxt e_seg = true
              · have : st'.nxt = e_seg := by rw [hst'_nxt, hlt]; rfl
                rw [this]; exact hle_ed_eseg
              · have hnxt_eq : st'.nxt = st.nxt := by rw [hst'_nxt, Bool.eq_false_iff.mpr hlt]; rfl
                rw [hnxt_eq]
                rcases he_data_bound hpos with hle_ed | ⟨h0, hh0, hseq0⟩
                · have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                    cases h0 : (ourFinSeq pre).isSome <;> simp [h0] at hnxt_le <;> omega
                  have hed_b : (e_data - st.una).toNat ≤ 1073725442 := by omega
                  rw [le32_iff]
                  have hsp1 := u32_sub_add_split st.una e_data st.nxt
                  have hsp2 := u32_sub_add_split st.una st.nxt e_data
                  have hlt_a : (st.nxt - e_data).toNat < 4294967296 := (st.nxt - e_data).toBitVec.isLt
                  have hlt_b : (e_data - st.nxt).toNat < 4294967296 := (e_data - st.nxt).toBitVec.isLt
                  by_cases hle_u : (e_data - st.una).toNat ≤ (st.nxt - st.una).toNat
                  · omega
                  · exfalso
                    have hlt_ed : lt32 st.nxt e_data = true := (lt32_iff _ _).mpr ⟨by omega, by omega⟩
                    have hlt_eseg : lt32 st.nxt e_seg = true := by
                      rw [lt32_iff, he_seg_data]
                      have hsp3 := u32_sub_add_split st.nxt e_data (e_data + UInt32.ofNat (if t.seg.header.flags.fin then 1 else 0))
                      rw [u32_add_sub_cancel_left, u32_ofNat_toNat] at hsp3
                      have h1 := (lt32_iff _ _).mp hlt_ed
                      cases hft : t.seg.header.flags.fin <;> simp [hft] at hsp3 ⊢ <;> omega
                    exact hlt hlt_eseg
                · obtain ⟨b1, b2, b3, b4⟩ := hheld h0 hh0
                  have hed_last : e_data = h0.seq + 1 := by
                    rw [hseq0]; dsimp only [e_data]
                    have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat (t.seg.data.length - 1) + 1 := by
                      apply u32_eq_of_toNat_eq
                      rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (_ + 1) % _; omega
                    rw [h1, u32_add_assoc]
                  rw [le32_iff, hed_last]
                  have hsp1 := u32_sub_add_split (h0.seq + 1) h0.keepUntil st.nxt
                  have hsp2 := u32_sub_add_split st.una h0.keepUntil st.nxt
                  have hsp3 := u32_sub_add_split h0.seq (h0.seq + 1) h0.keepUntil
                  have h1 : (h0.seq + 1 - h0.seq).toNat = 1 := by rw [u32_add_sub_cancel_left]; rfl
                  have hlt1 : (st.nxt - h0.keepUntil).toNat < 4294967296 := (st.nxt - h0.keepUntil).toBitVec.isLt
                  have hlt2 : (h0.keepUntil - (h0.seq + 1)).toNat < 4294967296 := (h0.keepUntil - (h0.seq + 1)).toBitVec.isLt
                  have hnxt_b : (st.nxt - st.una).toNat ≤ 1073725442 := by
                    cases h0' : (ourFinSeq pre).isSome <;> simp [h0'] at hnxt_le <;> omega
                  rw [h1] at hsp3
                  have hku_nxt : (st.nxt - h0.keepUntil).toNat = (st.nxt - st.una).toNat - (h0.keepUntil - st.una).toNat := by omega
                  have h1_ku : (h0.keepUntil - (h0.seq + 1)).toNat = (h0.keepUntil - h0.seq).toNat - 1 := by omega
                  omega
            refine ⟨hle_ed_nxt', fun i hi => ?_⟩
            by_cases hany : (sentOctets a pre).any (fun h => h.seq == t.seg.firstDataSeq + UInt32.ofNat i) = true
            · exact Or.inl hany
            · right
              have hdw_i := hdw' i hi
              set yi := t.seg.firstDataSeq + UInt32.ofNat i
              have hed_yi : (e_data - yi).toNat = t.seg.data.length - i := by
                dsimp only [e_data, yi]
                have hsub : t.seg.firstDataSeq + UInt32.ofNat t.seg.data.length - (t.seg.firstDataSeq + UInt32.ofNat i) =
                    UInt32.ofNat (t.seg.data.length - i) := by
                  have h1 : UInt32.ofNat t.seg.data.length = UInt32.ofNat i + UInt32.ofNat (t.seg.data.length - i) := by
                    apply u32_eq_of_toNat_eq
                    rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; omega
                  rw [h1, ← u32_add_assoc]
                  exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                rw [hsub, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
              have hed_range : 1 ≤ (e_data - st.una).toNat ∧ (e_data - st.una).toNat ≤ 1073790977 := by
                cases hpw : peerAckWindow a pre with
                | none =>
                  rw [hpw] at hdw_i
                  have hsyn_t : t.seg.header.flags.syn = true := hdw_i
                  have hwnd_none : st.wnd = none := by
                    unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
                    cases hw0 : st.wnd with
                    | none => rfl
                    | some _ => rw [hw0] at hpw; cases hpw
                  have huna_iss : st.una = iss := (hiss_eq iss hiss).2 hwnd_none
                  have hseq_iss : t.seg.header.seq = iss := hsr.2.2.2.1 hsyn_t iss hiss
                  have hed_val : (e_data - st.una).toNat = 1 + t.seg.data.length := by
                    dsimp only [e_data]; unfold Segment.firstDataSeq
                    simp only [hsyn_t, ↓reduceIte, hseq_iss, huna_iss]
                    have h1 : iss + 1 + UInt32.ofNat t.seg.data.length - iss = UInt32.ofNat (1 + t.seg.data.length) := by
                      have h2 : UInt32.ofNat (1 + t.seg.data.length) = 1 + UInt32.ofNat t.seg.data.length := by
                        apply u32_eq_of_toNat_eq
                        rw [u32_add_toNat, u32_ofNat_toNat, u32_ofNat_toNat]; show _ = (1 + _) % _; omega
                      rw [h2, u32_add_assoc]; exact u32_eq_of_toNat_eq (u32_add_sub_cancel_left _ _)
                    rw [h1, u32_ofNat_toNat, Nat.mod_eq_of_lt (by omega)]
                  omega
                | some pw =>
                  rw [hpw] at hdw_i
                  unfold peerAckWindow at hpw; rw [show sndState a pre = st from rfl] at hpw
                  cases hw0 : st.wnd with
                  | none => rw [hw0] at hpw; cases hpw
                  | some w3 =>
                    rw [hw0] at hpw; simp only [Option.map_some, Option.some.injEq] at hpw; subst hpw
                    have hw_le := hwnd_le w3.1 w3.2.1 w3.2.2 hw0
                    have hsp := u32_sub_add_split st.una yi e_data
                    rcases hdw_i with h1 | ⟨_, h2⟩ | ⟨hsb, _, _⟩
                    · omega
                    · rw [h2] at hsp; omega
                    · exact absurd hsb hany
              have hle_ed := (le32_iff _ _).mp hle_ed_nxt'
              have hnxt'_b : (st'.nxt - st.una).toNat ≤ 1073725442 := by
                have := he_seg_ok.1
                cases hof' : (ourFinSeq (pre ++ [.sent t])).isSome <;> simp [hof'] at this <;> omega
              have hsp := u32_sub_add_split st.una e_data st'.nxt
              exact ⟨hed_range.1, by omega⟩
          unfold SndOctetsInv; dsimp only
          rw [show sndState a (pre ++ [.sent t]) = st' from rfl, hps_id, hst'_iss, hst'_una, hst'_wnd, hst'_sa]
          refine ⟨(fun h => by cases h),
            (fun iss' h => by
              obtain rfl := Option.some.inj h
              exact ⟨fun hnsa => ⟨((hiss_eq iss hiss).1 hnsa).1,
                Nat.le_trans ((hiss_eq iss hiss).1 hnsa).2 hmain_nxt.2.2.1⟩,
                (hiss_eq iss hiss).2⟩),
            hsyn_ps,
            (fun f hf => ⟨rfl, hmain_nxt.1 f hf, ?_⟩),
            hwnd_le,
            (fun _ => ⟨hmain_nxt.2.1, ?_⟩)⟩
          · rw [hfin'_eq] at hf
            cases hof0 : ourFinSeq pre with
            | some f0 => exact (hfin_nxt f0 hof0).2.2
            | none =>
              rw [hof0] at hf
              cases hft : t.seg.header.flags.fin with
              | false => simp [hft] at hf
              | true =>
                have hsy_f : t.seg.header.flags.syn = false := by
                  cases hsy : t.seg.header.flags.syn
                  · rfl
                  · have := hsyn_nofin hsy; rw [hft] at this; cases this
                have hsync := (hsr.2.2.2.2.2.2.1 hsy_f hrst_f).1
                unfold synced phase established at hsync
                cases hps0 : (peerSyn pre).isSome with
                | true => rfl
                | false =>
                  rw [hps0] at hsync
                  simp only [Bool.false_and, Bool.false_or, Bool.false_eq_true, ↓reduceIte] at hsync
                  cases h0 : (ourSyns pre).isEmpty <;> simp [h0] at hsync
          dsimp only at hso_eq
          rw [hso_eq, show sndState a pre = st from rfl, hskip_f]
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply hfold_ok st.una st'.nxt _ (sentOctets a pre) (by have := hmain_nxt.2.1; split at this <;> omega)
            (fun h hh => by obtain ⟨a1, a2, a3, a4⟩ := hheld h hh; exact ⟨a1, a2, a3, le_trans a4 hmain_nxt.2.2.1⟩)
            (fun hpos => (hmain_nxt.2.2.2 hpos).2)
            (fun hpos => (hmain_nxt.2.2.2 hpos).1)

/-- The outstanding sequence space fits the largest scaled peer window,
with one sequence position for an initial SYN or a probe and one for FIN. -/
theorem sndFlight_le_window_max_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat ≤
      1073725441 + (if (ourFinSeq p).isSome then 1 else 0) :=
  ((sndOctetsInv_of_eventOk events).2.2.2.2.2 selected).1

theorem sndFlight_lt_half_of_eventOk {net : Network} {cfg : LocalConfig} {a : Agreed}
    {p : List Event} (events : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (selected : (sndState a p).iss.isSome = true) :
    ((sndState a p).nxt - (sndState a p).una).toNat < 2147483648 := by
  have bound := sndFlight_le_window_max_of_eventOk events selected
  split_ifs at bound <;> omega

theorem outstanding_sndStep_sent (a : Agreed) (st : SndState) (p : List Event)
    (x : Tx) (y : UInt32)
    (flight : (st.nxt - st.una).toNat < 2147483648)
    (old : outstanding st y = true) :
    outstanding (sndStep a st (p, .sent x)) y = true := by
  simp only [sndStep, Prod.snd]
  split
  · exact old
  · cases selected : st.iss with
    | none => simp [outstanding, selected] at old
    | some iss =>
      simp only [selected]
      split
      · rename_i forward
        have hop := (lt32_iff _ _).mp forward
        have split := u32_sub_add_split st.una st.nxt (x.seg.header.seq + UInt32.ofNat x.seg.segLen)
        have grows : (st.nxt - st.una).toNat ≤
            (x.seg.header.seq + UInt32.ofNat x.seg.segLen - st.una).toNat := by
          rw [Nat.mod_eq_of_lt (by omega)] at split
          omega
        simp only [outstanding, selected, Option.isSome_some, Bool.true_and] at old ⊢
        rw [TcpLayerAcceptable.inRange32_eq, decide_eq_true_eq] at old ⊢
        exact lt_of_lt_of_le old grows
      · simpa only [outstanding, selected] using old

/-- For any `ValidTraceUntimed` trace `p` whose `sndState` matches `(una, max)`
with `max - una ≤ 1073741826`, every byte `y ∈ [max, una + 2^31)` satisfies
`sentBefore a p (UInt32.ofNat y) = false`. -/
theorem sentBefore_false_of_ge_max {Secret : Type}
    {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {a : Agreed} {p : List Event}
    (hv : ValidTraceUntimed cfgOf secret net tolPpm a p)
    {una max y : Nat}
    (hiss_or : (sndState a p).iss = none ∨
      ((sndState a p).una = UInt32.ofNat una ∧ (sndState a p).nxt = UInt32.ofNat max ∧
       una ≤ max ∧ max - una ≤ 1073741826))
    (hge : max ≤ y) (hlt : y < una + 2147483648) :
    sentBefore a p (UInt32.ofNat y) = false := by
  have hinv := sndOctetsInv_of_eventOk hv.2.2.2.2.2.2.2.2.2.2
  rcases hiss_or with hnone | ⟨huna, hnxt, hle_um, hdiff⟩
  · unfold sentBefore
    rw [(hinv.1 hnone).1]; rfl
  · cases hiss : (sndState a p).iss with
    | none =>
      unfold sentBefore; rw [(hinv.1 hiss).1]; rfl
    | some iss =>
      have hiss_some : (sndState a p).iss.isSome = true := by rw [hiss]; rfl
      obtain ⟨_, hheld⟩ := hinv.2.2.2.2.2 hiss_some
      unfold sentBefore
      rw [Bool.eq_false_iff]
      intro hany
      obtain ⟨h, hh, hseq⟩ := List.any_eq_true.mp hany
      have hseq_eq : h.seq = UInt32.ofNat y := beq_iff_eq.mp hseq
      obtain ⟨b1, b2, b3, b4⟩ := hheld h hh
      have hy_sub : (h.seq - (sndState a p).una).toNat = y - una := by
        rw [hseq_eq, huna]
        exact u32_ofNat_sub_ofNat (by omega) (by omega)
      have hnxt_sub : ((sndState a p).nxt - (sndState a p).una).toNat = max - una := by
        rw [hnxt, huna]
        exact u32_ofNat_sub_ofNat hle_um (by omega)
      have hsp := u32_sub_add_split (sndState a p).una h.seq h.keepUntil
      omega

/-! ## `IsDataUserEntry` snoc preservation of streams, settings, and state -/

theorem sendStream_snoc_send {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) (u p : Bool) :
    sendStream (tr ++ [.user t (.send d u p)]) = sendStream tr ++ d := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  simp

theorem sendStream_snoc_nonSend {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d u p, e ≠ .user t (.send d u p)) :
    sendStream (tr ++ [e]) = sendStream tr := by
  unfold sendStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c =>
    cases c with
    | send d u p => exact absurd rfl (hne t d u p)
    | _ => simp
  | _ => simp

theorem written_snoc_send {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) (u p : Bool) :
    written (tr ++ [.user t (.send d u p)]) = written tr + d.length := by
  unfold written
  rw [sendStream_snoc_send, List.length_append]

theorem written_snoc_nonSend {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d u p, e ≠ .user t (.send d u p)) :
    written (tr ++ [e]) = written tr := by
  unfold written
  rw [sendStream_snoc_nonSend tr hne]

theorem receivedStream_snoc_receive {Message : Type} (tr : List (Entry Message))
    (t : Nat) (d : Bytes) :
    receivedStream (tr ++ [.user t (.receive d)]) = receivedStream tr ++ d := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]
  simp

theorem receivedStream_snoc_nonReceive {Message : Type} (tr : List (Entry Message)) {e : Entry Message}
    (hne : ∀ t d, e ≠ .user t (.receive d)) :
    receivedStream (tr ++ [e]) = receivedStream tr := by
  unfold receivedStream
  rw [List.filterMap_append, List.flatten_append]
  cases e with
  | user t c =>
    cases c with
    | receive d => exact absurd rfl (hne t d)
    | _ => simp
  | _ => simp

theorem sentNew_snoc_dataUser {Message : Type} (a : Agreed) (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) :
    sentNew a (tr ++ [e]) = sentNew a tr := by
  unfold sentNew
  rw [TcpLayerUser.prefixes_snoc, List.map_append, List.sum_append]
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp

theorem lastCall_snoc_dataUser {Message α : Type} (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) (f : UserCall → Option α)
    (hsend : ∀ d u p, f (.send d u p) = none) (hrecv : ∀ d, f (.receive d) = none) :
    lastCall (tr ++ [e]) f = lastCall tr f := by
  unfold lastCall
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
  rcases he with ⟨_, d, u, p, rfl⟩ | ⟨_, d, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · simp [hsend]
  · simp [hrecv]
  · simp
  · simp

theorem proj_snoc_dataUser {Message : Type} (tr : List (Entry Message))
    {e : Entry Message} (he : IsDataUserEntry e) :
    proj (tr ++ [e]) = proj tr := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    exact proj_snoc_none _ _ rfl

theorem dataUser_preserves_meta {Message : Type} (cfg : EndpointConfig) (a : Agreed)
    (l : List (Ev Message)) (reopened : Bool) {e : Entry Message} (he : IsDataUserEntry e) :
    let tr := entries l
    let tr' := entries (l ++ [.entry e])
    proj tr' = proj tr ∧
    nagleOn cfg tr' = nagleOn cfg tr ∧
    reportsOn cfg tr' = reportsOn cfg tr ∧
    diffservNow cfg tr' = diffservNow cfg tr ∧
    ttlNow cfg tr' = ttlNow cfg tr ∧
    openedPassively tr' = openedPassively tr ∧
    listening tr' = listening tr ∧
    listens (l ++ [.entry e]) = listens l ∧
    connectionLive a tr' reopened = connectionLive a tr reopened ∧
    tr'.any Entry.closeCall = tr.any Entry.closeCall ∧
    tr'.any Entry.abortCall = tr.any Entry.abortCall := by
  intro tr tr'
  have htr' : tr' = tr ++ [e] := entries_snoc_entry l e
  have hpr : proj tr' = proj tr := by rw [htr']; exact proj_snoc_dataUser tr he
  have hcl_f : Entry.closeCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hab_f : Entry.abortCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hop_f : Entry.openCall e = false := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨hpr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold nagleOn; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold reportsOn; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold diffservNow; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold ttlNow; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold openedPassively; rw [htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold listening; rw [hpr, htr', lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold listens; rw [entries_snoc_entry, lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold connectionLive; rw [hpr, htr', List.any_append]; simp [hop_f]
  · rw [htr', List.any_append]; simp [hcl_f]
  · rw [htr', List.any_append]; simp [hab_f]

private theorem dataUser_ne_sent {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (s : Tx) (n : SendMore) : e ≠ .sent s n := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

private theorem dataUser_ne_cong {Message : Type} {e : Entry Message} (he : IsDataUserEntry e)
    (t : Nat) (c : CongestionVars) : e ≠ .congestion t c := by
  rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    intro h <;> cases h

private theorem dataUser_preserves_extra {Message : Type} (cfg : EndpointConfig) (a : Agreed)
    (tr : List (Entry Message)) {e : Entry Message} (he : IsDataUserEntry e) :
    cubicOn (tr ++ [e]) = cubicOn tr ∧
    r2Now cfg (tr ++ [e]) = r2Now cfg tr ∧
    userTimeoutNow (tr ++ [e]) = userTimeoutNow tr ∧
    keepAliveNow cfg (tr ++ [e]) = keepAliveNow cfg tr ∧
    congestionNow (tr ++ [e]) = congestionNow tr ∧
    dupAcks a (tr ++ [e]) = dupAcks a tr ∧
    inRecovery a (tr ++ [e]) = inRecovery a tr ∧
    lossEpisode a (tr ++ [e]) = lossEpisode a tr ∧
    reducedThisWindow a (tr ++ [e]) = reducedThisWindow a tr := by
  have hcn : congestionNow (tr ++ [e]) = congestionNow tr := by
    unfold congestionNow
    rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.filterMap_cons]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hda : dupAcks a (tr ++ [e]) = dupAcks a tr := by
    unfold dupAcks; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hir : inRecovery a (tr ++ [e]) = inRecovery a tr := by
    unfold inRecovery; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hle : lossEpisode a (tr ++ [e]) = lossEpisode a tr := by
    unfold lossEpisode; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hlro : lastReductionOffset a (tr ++ [e]) = lastReductionOffset a tr := by
    unfold lastReductionOffset; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  refine ⟨?_, ?_, ?_, ?_, hcn, hda, hir, hle, ?_⟩
  · unfold cubicOn; rw [lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold r2Now; rw [lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold userTimeoutNow; rw [lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold keepAliveNow; rw [lastCall_snoc_dataUser tr he _ (fun _ _ _ => rfl) (fun _ => rfl)]
  · unfold reducedThisWindow; rw [hlro, proj_snoc_dataUser tr he, sentNew_snoc_dataUser a tr he]

theorem listenCarried_snoc_nonSetting {Message : Type} {a : Agreed}
    {l : List (Ev Message)} {e : Entry Message}
    (hph_snoc : phase a (proj (entries (l ++ [Ev.entry e]))) ≠ .start)
    (hns : ∀ t c, e = .user t c → isListenerSetting c = false) :
    listenCarried a (l ++ [Ev.entry e]) = listenCarried a l := by
  have hpre : startPrefix a (l ++ [Ev.entry e]) = startPrefix a l := by
    unfold startPrefix
    have hlen : (l ++ [Ev.entry e]).length + 1 = (l.length + 1) + 1 := by simp
    rw [hlen, List.range_succ, List.filter_append]
    have hlast_f : (phase a (proj (entries ((l ++ [Ev.entry e]).take (l.length + 1)))) == .start) = false := by
      rw [show (l ++ [Ev.entry e]).take (l.length + 1) = l ++ [Ev.entry e] from
        List.take_of_length_le (by simp)]
      exact beq_false_of_ne hph_snoc
    simp only [List.filter_cons, List.filter_nil, hlast_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
    have hflt : (List.range (l.length + 1)).filter
        (fun n => phase a (proj (entries ((l ++ [Ev.entry e]).take n))) == .start) =
        (List.range (l.length + 1)).filter
        (fun n => phase a (proj (entries (l.take n))) == .start) := by
      apply List.filter_congr
      intro n hn
      rw [List.mem_range] at hn
      rw [List.take_append_of_le_length (by omega)]
    rw [hflt]
    set idx := ((List.range (l.length + 1)).filter
      (fun n => phase a (proj (entries (l.take n))) == .start)).getLast?.getD 0
    have hidx_le : idx ≤ l.length := by
      dsimp only [idx]
      cases hgl : ((List.range (l.length + 1)).filter
          (fun n => phase a (proj (entries (l.take n))) == .start)).getLast? with
      | none => exact Nat.zero_le _
      | some k =>
        have hmem := List.mem_filter.mp (List.mem_of_getLast? hgl)
        have hlt := List.mem_range.mp hmem.1
        exact Nat.le_of_lt_succ hlt
    exact List.take_append_of_le_length hidx_le
  unfold listenCarried
  dsimp only
  rw [hpre]
  congr 1
  have hpre_le : (startPrefix a l).length ≤ l.length := by
    unfold startPrefix; simp
  rw [List.drop_append_of_le_length hpre_le, List.filter_append]
  cases e with
  | user t c => simp [hns t c rfl]
  | _ => simp

private theorem takeWhile_append_of_false {α : Type} (p : α → Bool) (xs : List α) (e : α)
    (hf : p e = false) :
    (xs ++ [e]).takeWhile p = xs.takeWhile p := by
  induction xs with
  | nil => simp [List.takeWhile, hf]
  | cons a t ih =>
    simp only [List.cons_append, List.takeWhile]
    cases hpa : p a <;> simp [hpa, ih]

private theorem takeWhile_length_le {α : Type} (p : α → Bool) (xs : List α) :
    (xs.takeWhile p).length ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.takeWhile, List.length_cons]
    cases p a
    · simp
    · simp; omega

theorem rtoAtReaction_snoc_nonReact {Message : Type} (p : RtoProfile) (a : Agreed)
    (tr : List (Entry Message)) (e : Entry Message) (i : Nat)
    (hi : i < tr.length) (hnr : e.isReaction = false) :
    rtoAtReaction p a (tr ++ [e]) i = rtoAtReaction p a tr i := by
  unfold rtoAtReaction reactionEnd
  dsimp only
  rw [List.drop_append_of_le_length (by omega),
      takeWhile_append_of_false Entry.isReaction _ e hnr]
  have hle : i + 1 + ((tr.drop (i + 1)).takeWhile Entry.isReaction).length ≤ tr.length := by
    have h1 := takeWhile_length_le Entry.isReaction (tr.drop (i + 1))
    simp only [List.length_drop] at h1
    omega
  rw [List.take_append_of_le_length hle]

theorem dataUser_preserves_sync {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {last : Inc Msg}
    {e : Entry Msg} (he : IsDataUserEntry e)
    (hm : RowMatchesInc lwB lwE l nm row last)
    (hst : row'.state = row.state) (hends : row'.ends = row.ends)
    (hag : row'.agreed = row.agreed) (hcong : row'.congestion = row.congestion)
    (hcc : row'.cc = row.cc) (hecn : row'.ecn = row.ecn)
    (hkarn : row'.karn = row.karn) (htim : row'.timers = row.timers)
    (huna : row'.send.una = row.send.una) (hmax : row'.send.max = row.send.max)
    (hnag : row'.nagle = row.nagle) (hret : row'.retrans = row.retrans)
    (hut : row'.user_timeout_ms = row.user_timeout_ms) (hka : row'.keep_alive_ms = row.keep_alive_ms)
    (hrep : row'.reports = row.reports) (htos : row'.tos = row.tos)
    (hhop : row'.hop_limit = row.hop_limit) (hop : row'.opened = row.opened)
    (hloss_fl : row'.send_cold.loss_flight = row.send_cold.loss_flight)
    (hep_bud : row'.send_cold.ep_seg_budget = row.send_cold.ep_seg_budget)
    (hep_sent : row'.send_cold.ep_seg_sent = row.send_cold.ep_seg_sent)
    (hep_rend : row'.send_cold.ep_round_end = row.send_cold.ep_round_end)
    (hprev_st : row'.send_cold.prev_loss_start = row.send_cold.prev_loss_start)
    (hprev_end : row'.send_cold.prev_loss_end = row.send_cold.prev_loss_end)
    (hhas_rxw : row'.has_rx_ack_window = row.has_rx_ack_window)
    (hlast_rxw : row'.last_rx_ack_window = row.last_rx_ack_window) :
    let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
    let tr' := entries last'.log
    (nagleOn tcpEndpointConfig tr' = (match row'.nagle with | .On => true | .Off => false) ∧
     cubicOn tr' = (match row'.cc.algorithm with | .Cubic => true | .Reno => false) ∧
     r2AboveR1 tcpEndpointConfig.r1 (r2Now tcpEndpointConfig tr') =
       (if row'.retrans.r2_ms = seq.FAR then none else some (.elapsed row'.retrans.r2_ms.val)) ∧
     row'.retrans.r1_ms.val = 3000 ∧
     userTimeoutNow tr' = (if row'.user_timeout_ms = seq.FAR then none else some row'.user_timeout_ms.val) ∧
     (keepAliveNow tcpEndpointConfig tr').1 = (row'.keep_alive_ms != seq.FAR) ∧
     (row'.keep_alive_ms ≠ seq.FAR → (keepAliveNow tcpEndpointConfig tr').2 = row'.keep_alive_ms.val) ∧
     reportsOn tcpEndpointConfig tr' = (match row'.reports.enabled with | .On => true | .Off => false) ∧
     diffservNow tcpEndpointConfig tr' = row'.tos.val / 4 ∧
     ttlNow tcpEndpointConfig tr' = (match row'.hop_limit with | none => tcpEndpointConfig.ttl | some v => v.val) ∧
     openedPassively tr' = (match row'.opened with | .Passive => true | .Active => false)) ∧
    (HasFourTuple row'.state → established last'.agreed last'.proto = true →
      (∃ c, congestionNow tr' = some c ∧
        c.cwnd = row'.congestion.cwnd.val ∧ c.ssthresh = row'.congestion.ssthresh.val ∧ c.smss = row'.congestion.mss.val) ∧
      row'.agreed.send_mss.val ≤ row'.congestion.mss.val ∧
      row'.congestion.mss.val ≤
        min last'.agreed.sendMss (match row'.ends.network with | .V4 _ _ => 1460 | .V6 _ _ => 1220) -
          (match row'.agreed.stamps with | .On => 12 | .Off => 0) ∧
      (row'.congestion.duplicate_acks.val ≥ 3 ↔ dupAcks last'.agreed tr' ≥ 3) ∧
      (row'.congestion.duplicate_acks.val < 3 → row'.congestion.duplicate_acks.val = dupAcks last'.agreed tr') ∧
      (row'.congestion.recovery = .Fast ↔
        (inRecovery last'.agreed tr' = true ∨ (lossEpisode last'.agreed tr').1.isSome = true)) ∧
      (inRecovery last'.agreed tr' = true → (lossEpisode last'.agreed tr').1.isSome = true) ∧
      (∀ ep, (lossEpisode last'.agreed tr').1 = some ep →
        ep.recover = UInt32.ofNat (row'.congestion.recover.val + 1) ∧
        ep.flight = row'.send_cold.loss_flight.val ∧
        row'.send.una.val ≤ row'.congestion.recover.val + 1 ∧
        row'.congestion.recover.val + 1 ≤ row'.send.max.val ∧
        row'.send_cold.ep_seg_budget.val ≤ max (ep.segments / 2) 1 ∧
        row'.send_cold.ep_seg_sent.val ≤ row'.send_cold.ep_seg_budget.val ∧
        row'.send.una.val ≤ row'.send_cold.ep_round_end.val ∧
        row'.send_cold.ep_round_end.val ≤ row'.send.max.val ∧
        ∀ i s n, i < tr'.length →
          tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          (lossEpisode last'.agreed (tr'.take i)).1 = some ep →
          (∃ y : Nat, row'.send.una.val ≤ y ∧ y < row'.send.max.val ∧
            occupies s.seg (UInt32.ofNat y) = true) →
          (((List.range tr'.length).filter fun k =>
            decide (i ≤ k) &&
            (match tr'[k]? with
             | some (.sent z _) =>
                 streamSend last'.agreed (proj (tr'.take k)) z.seg &&
                 decide (0 < z.seg.segLen) &&
                 (lossEpisode last'.agreed (tr'.take k)).1.isSome
             | _ => false)).length) ≤ row'.send_cold.ep_seg_sent.val) ∧
      (rtoRecoveryPoint last'.agreed tr' ≠ none →
        row'.send.una.val ≤ row'.congestion.recover.val + 1) ∧
      (row'.has_rx_ack_window = true ↔
        ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).isEmpty = false) ∧
      (∀ r, ((rxs last'.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast? = some r →
        row'.last_rx_ack_window.val = r.seg.header.window.toNat) ∧
      (match (lossEpisode last'.agreed tr').2 with
       | none => row'.send_cold.prev_loss_end = 0#u64
       | some w =>
           row'.send_cold.prev_loss_end ≠ 0#u64 ∧
           UInt32.ofNat row'.send_cold.prev_loss_start.val = w.start ∧
           UInt32.ofNat row'.send_cold.prev_loss_end.val = w.windowEnd ∧
           row'.send_cold.prev_loss_start.val < row'.send_cold.prev_loss_end.val ∧
           row'.send.una.val < row'.send_cold.prev_loss_end.val ∧
           row'.send_cold.prev_loss_end.val - row'.send_cold.prev_loss_start.val < 2147483648 ∧
           row'.send_cold.prev_loss_start.val - row'.send.una.val < 2147483648) ∧
      (row'.congestion.recovery ≠ .Fast →
        ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            let caSum := (((List.range tr'.length).filter (fun k => i < k ∧ k ≤ tr'.length - 1)).map
              fun k => match tr'[k]?, congestionNow (tr'.take k) with
                | some (.congestion _ c), some pc =>
                  if cubicOn (tr'.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                     caGrowth last'.agreed (tr'.take k) = true
                  then c.cwnd - pc.cwnd else 0
                | _, _ => 0).sum
            (row'.congestion.round_end.val ≤ y → caSum = 0) ∧
            (y < row'.congestion.round_end.val → caSum ≤ maxSmssInRange tr' i (tr'.length - 1)))) ∧
    (HasFourTuple row'.state →
      (ectEver last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnMayMark last'.proto = true → row'.agreed.ecn = .On) ∧
      (ecnRequired last'.proto = true → row'.agreed.ecn = .On) ∧
      (eceOn last'.proto = true ↔ row'.ecn.ece_owed = true) ∧
      (cwrPending last'.agreed last'.proto = true → row'.ecn.cwr_owed = true) ∧
      (row'.ecn.cwr_owed = true → ectEver last'.proto = true →
        cwrPending last'.agreed last'.proto = true) ∧
      ((row'.send.una.val < row'.ecn.reduced_until.val ∨
          row'.send.max.val ≤ row'.ecn.reduced_until.val) →
        reducedThisWindow last'.agreed tr' = true) ∧
      (row'.state ≠ .TimeWait → row'.ecn.timer_hold = true → row'.timers.retransmit ≠ seq.FAR) ∧
      (row'.state ≠ .TimeWait →
        ∀ i x m, tr'[i]? = some (.received x m) → x.d.action = .process →
          x.seg.header.flags.ece = true → ecnMayMark (proj (tr'.take i)) = true →
          reducedThisWindow last'.agreed (tr'.take i) = false →
          ∀ c, congestionNow (tr'.take i) = some c → c.cwnd ≤ c.smss →
          (∀ j, i < j → j < tr'.length → ∀ e', tr'[j]? = some e' →
            match e' with | .timerExpired _ => False | _ => True) →
          row'.ecn.timer_hold = true ∧
          (x.t : Rat) + rtoAtReaction tcpEndpointConfig.rto last'.agreed tr' i ≤
            (row'.timers.retransmit.val : Rat))) ∧
    (HasFourTuple row'.state →
      (row'.karn.active = true →
        row'.send.una.val < row'.karn.seq.val ∧ row'.karn.seq.val ≤ row'.send.max.val ∧
        ∃ i s n, i < tr'.length ∧ tr'[i]? = some (.sent s n) ∧
          s.t = row'.karn.sent_at.val ∧
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true ∧
          sentOnce last'.agreed tr' i s ∧
          occupies s.seg (UInt32.ofNat (row'.karn.seq.val - 1)) = true) ∧
      (row'.agreed.stamps = .Off → row'.karn.active = false →
        ∀ i s n, i < tr'.length → tr'[i]? = some (.sent s n) →
          streamSend last'.agreed (proj (tr'.take i)) s.seg = true →
          sentOnce last'.agreed tr' i s →
          ∀ y : Nat, row'.send.una.val ≤ y → y < row'.send.max.val →
            occupies s.seg (UInt32.ofNat y) = true →
            (∃ k t r, i < k ∧ k < tr'.length ∧ tr'[k]? = some (.rtt t r)) ∨
            (∃ k e0, i < k ∧ k < tr'.length ∧ tr'[k]? = some e0 ∧
              match e0 with
              | .lossDetected _ _ | .timerExpired _ => True
              | .sent z _ => ∃ y', retransmits last'.agreed (proj (tr'.take k)) z.seg y' = true
              | _ => False))) := by
  intro last' tr'
  set tr := entries last.log
  have hlog' : last'.log = last.log ++ [.entry e] := by unfold Conn.log; simp [last', List.append_assoc]
  have htr' : tr' = tr ++ [e] := by dsimp only [tr', tr]; rw [hlog', entries_snoc_entry]
  have hproto' : last'.proto = last.proto := by
    unfold Conn.proto; rw [hlog', entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hmeta := dataUser_preserves_meta tcpEndpointConfig last.agreed last.log last.start.isReopened he
  have hex := dataUser_preserves_extra tcpEndpointConfig last.agreed tr he
  have hrto_rec : rtoRecoveryPoint last.agreed (tr ++ [e]) = rtoRecoveryPoint last.agreed tr := by
    unfold rtoRecoveryPoint; rw [TcpLayerUser.prefixes_snoc, List.foldl_append]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  have hsentOnce_iff : ∀ i s, i < tr.length → (sentOnce last.agreed (tr ++ [e]) i s ↔ sentOnce last.agreed tr i s) := by
    intro i s hlti
    constructor
    · intro h j hltj hne z m hj hss y hocc hout
      exact h j (by simp; omega) hne z m (by rw [List.getElem?_append_left hltj]; exact hj)
        (by rw [List.take_append_of_le_length (Nat.le_of_lt hltj)]; exact hss) y hocc
        (fun l hl1 hl2 => by rw [List.take_append_of_le_length (by omega)]; exact hout l hl1 hl2)
    · intro h j hltj hne z m hj hss y hocc hout
      have hltj' : j < tr.length := by
        by_contra hge
        have heq : j = tr.length := by simp at hltj; omega
        subst heq; simp at hj; exact dataUser_ne_sent he z m hj
      rw [List.getElem?_append_left hltj'] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hltj')] at hss
      exact h j hltj' hne z m hj hss y hocc
        (fun l hl1 hl2 => by
          have := hout l hl1 hl2
          rwa [List.take_append_of_le_length (by omega)] at this)
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨s1, s2, s3, s3b, s4, s5, s6, s7, s8, s9, s10⟩ := hm.settings_sync
    rw [htr', hnag, hcc, hret, hut, hka, hrep, htos, hhop, hop]
    have htr_l : tr ++ [e] = entries (last.log ++ [.entry e]) := (entries_snoc_entry last.log e).symm
    refine ⟨by rw [htr_l, hmeta.2.1]; exact s1,
      by rw [hex.1]; exact s2,
      by rw [hex.2.1]; exact s3,
      s3b,
      by rw [hex.2.2.1]; exact s4,
      by rw [hex.2.2.2.1]; exact s5,
      by rw [hex.2.2.2.1]; exact s6,
      by rw [htr_l, hmeta.2.2.1]; exact s7,
      by rw [htr_l, hmeta.2.2.2.1]; exact s8,
      by rw [htr_l, hmeta.2.2.2.2.1]; exact s9,
      by rw [htr_l, hmeta.2.2.2.2.2.1]; exact s10⟩
  · intro hft hest
    have hft0 : HasFourTuple row.state := hst ▸ hft
    have hest0 : established last.agreed last.proto = true := hproto' ▸ hest
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := hm.cong_sync hft0 hest0
    rw [htr', hproto', show last'.agreed = last.agreed from rfl, hcong, hag, hends, huna, hmax,
        hloss_fl, hep_bud, hep_sent, hep_rend, hprev_st, hprev_end, hhas_rxw, hlast_rxw]
    refine ⟨by rw [hex.2.2.2.2.1]; exact c1, c2, c3,
      by rw [hex.2.2.2.2.2.1]; exact c4,
      by rw [hex.2.2.2.2.2.1]; exact c5,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c6,
      by rw [hex.2.2.2.2.2.2.1, hex.2.2.2.2.2.2.2.1]; exact c7,
      fun ep hep => ?_,
      by rw [hrto_rec]; exact c9,
      c10, c11,
      by rw [hex.2.2.2.2.2.2.2.1]; exact c12,
      fun hnf i s n hlti hi hss y hy1 hy2 hocc => ?_⟩
    · rw [hex.2.2.2.2.2.2.2.1] at hep
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := c8 ep hep
      refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, fun i s n hlti hi hss hle_i hocc => ?_⟩
      have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss hle_i
      have hfilt_eq :
          ((List.range (tr ++ [e]).length).filter fun k =>
            decide (i ≤ k) &&
            (match (tr ++ [e])[k]? with
             | some (.sent z _) =>
                 streamSend last.agreed (proj ((tr ++ [e]).take k)) z.seg &&
                 decide (0 < z.seg.segLen) &&
                 (lossEpisode last.agreed ((tr ++ [e]).take k)).1.isSome
             | _ => false)) =
          ((List.range tr.length).filter fun k =>
            decide (i ≤ k) &&
            (match tr[k]? with
             | some (.sent z _) =>
                 streamSend last.agreed (proj (tr.take k)) z.seg &&
                 decide (0 < z.seg.segLen) &&
                 (lossEpisode last.agreed (tr.take k)).1.isSome
             | _ => false)) := by
        rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append]
        have hlast_f : (decide (i ≤ tr.length) &&
            (match (tr ++ [e])[tr.length]? with
             | some (.sent z _) =>
                 streamSend last.agreed (proj ((tr ++ [e]).take tr.length)) z.seg &&
                 decide (0 < z.seg.segLen) &&
                 (lossEpisode last.agreed ((tr ++ [e]).take tr.length)).1.isSome
             | _ => false)) = false := by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
        simp only [List.filter_cons, List.filter_nil, hlast_f, Bool.false_eq_true, ↓reduceIte, List.append_nil]
        apply List.filter_congr
        intro k hk
        rw [List.mem_range] at hk
        rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
      rw [hfilt_eq]
      exact e9 i s n hlti' hi hss hle_i hocc
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      have hca_eq :
          (((List.range (tr ++ [e]).length).filter (fun k => i < k ∧ k ≤ (tr ++ [e]).length - 1)).map
            fun k => match (tr ++ [e])[k]?, congestionNow ((tr ++ [e]).take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn ((tr ++ [e]).take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed ((tr ++ [e]).take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum =
          (((List.range tr.length).filter (fun k => i < k ∧ k ≤ tr.length - 1)).map
            fun k => match tr[k]?, congestionNow (tr.take k) with
              | some (.congestion _ c), some pc =>
                if cubicOn (tr.take k) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                   caGrowth last.agreed (tr.take k) = true
                then c.cwnd - pc.cwnd else 0
              | _, _ => 0).sum := by
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.map_append, List.sum_append]
        have hlast0 : (match (tr ++ [e])[tr.length]?, congestionNow ((tr ++ [e]).take tr.length) with
            | some (.congestion _ c), some pc =>
              if cubicOn ((tr ++ [e]).take tr.length) = false ∧ pc.ssthresh ≤ pc.cwnd ∧
                 caGrowth last.agreed ((tr ++ [e]).take tr.length) = true
              then c.cwnd - pc.cwnd else 0
            | _, _ => 0) = 0 := by
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlast0, Nat.add_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rw [hflt]; congr 1
        apply List.map_congr_left; intro k hk
        rw [List.mem_filter, List.mem_range] at hk
        rw [List.getElem?_append_left hk.1, List.take_append_of_le_length (Nat.le_of_lt hk.1)]
      have hmax_eq : maxSmssInRange (tr ++ [e]) i ((tr ++ [e]).length - 1) = maxSmssInRange tr i (tr.length - 1) := by
        unfold maxSmssInRange
        rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, List.range_succ,
          List.filter_append, List.filterMap_append]
        simp only [List.filter_cons, List.filter_nil, hlti', Nat.le_refl, and_self, decide_true,
          ↓reduceIte, List.filterMap_cons, List.filterMap_nil,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]
        have hflt : (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length)) =
            (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) := by
          apply List.filter_congr; intro k hk; rw [List.mem_range] at hk
          have h1 : k ≤ tr.length := Nat.le_of_lt hk
          have h2 : k ≤ tr.length - 1 := by omega
          simp [h1, h2]
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
          (simp only [List.append_nil]; congr 1; rw [hflt]; apply List.filterMap_congr; intro k hk;
           rw [List.mem_filter, List.mem_range] at hk; rw [List.getElem?_append_left hk.1])
      dsimp only
      rw [hca_eq, hmax_eq]
      exact c13 hnf i s n hlti' hi hss y hy1 hy2 hocc
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := hm.ecn_sync hft0
    rw [hproto', htr', show last'.agreed = last.agreed from rfl, hst, hag, hecn, huna, hmax, htim]
    refine ⟨e1, e2, e3, e4, e5, e6, fun hlt => by rw [hex.2.2.2.2.2.2.2.2]; exact e7 hlt, e8, ?_⟩
    intro hntw i x m hi hpr hece hmay hred c hc hcw hnote
    have hlti : i < tr.length := by
      by_contra hge
      have hlen : i < (tr ++ [e]).length := by
        by_contra hge'
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge')] at hi; cases hi
      have heq : i = tr.length := by simp at hlen; omega
      subst heq
      simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
        Option.some.injEq] at hi
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hi
    rw [List.getElem?_append_left hlti] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlti)] at hmay hred hc
    have hnr : e.isReaction = false := by
      rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
    rw [rtoAtReaction_snoc_nonReact _ _ _ _ i hlti hnr]
    exact e9 hntw i x m hi hpr hece hmay hred c hc hcw
      (fun j hij hjlt e' hj => hnote j hij (by simp [tr]; omega) e' (by rw [List.getElem?_append_left hjlt]; exact hj))
  · intro hft
    have hft0 : HasFourTuple row.state := hst ▸ hft
    obtain ⟨k1, k2⟩ := hm.karn_sync hft0
    rw [htr', show last'.agreed = last.agreed from rfl, hkarn, huna, hmax, hag]
    have htr_def : entries last.log = tr := rfl
    refine ⟨fun hact => ?_, fun hoff hnf i s n hlti hi hss hso y hy1 hy2 hocc => ?_⟩
    · obtain ⟨h1, h2, i, s, n, hlti, hi, ht, hss, hso, hocc⟩ := k1 hact
      rw [htr_def] at hlti hi hss hso
      exact ⟨h1, h2, i, s, n, by simp; omega, by rw [List.getElem?_append_left hlti]; exact hi, ht,
        by rw [List.take_append_of_le_length (Nat.le_of_lt hlti)]; exact hss,
        (hsentOnce_iff i s hlti).mpr hso, hocc⟩
    · have hlti' : i < tr.length := by
        by_contra hge
        have heq : i = tr.length := by simp at hlti; omega
        subst heq; simp at hi; exact dataUser_ne_sent he s n hi
      rw [List.getElem?_append_left hlti'] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hlti')] at hss
      rcases k2 hoff hnf i s n hlti' hi hss ((hsentOnce_iff i s hlti').mp hso) y hy1 hy2 hocc with
        ⟨k, t, r, hik, hltk, hk⟩ | ⟨k, ev0, hik, hltk, hk, hme⟩
      · rw [htr_def] at hltk hk
        exact Or.inl ⟨k, t, r, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk⟩
      · rw [htr_def] at hltk hk
        refine Or.inr ⟨k, ev0, hik, by simp; omega, by rw [List.getElem?_append_left hltk]; exact hk, ?_⟩
        cases ev0 with
        | sent z m => simpa only [List.take_append_of_le_length (Nat.le_of_lt hltk)] using hme
        | _ => exact hme

theorem connectionLive_of_listening {Message : Type} {a : Agreed}
    {tr : List (Entry Message)} {reopened : Bool}
    (hlis : listening tr = true) :
    connectionLive a tr reopened = true := by
  unfold listening at hlis
  simp only [Bool.and_eq_true, beq_iff_eq] at hlis
  obtain ⟨⟨⟨hlc, hne⟩, _⟩, _⟩ := hlis
  have hop : tr.any Entry.openCall = true := by
    unfold lastCall at hlc
    have hmem := List.mem_of_head? hlc
    obtain ⟨e, he, hfm⟩ := List.mem_filterMap.mp hmem
    refine List.any_eq_true.mpr ⟨e, List.mem_reverse.mp he, ?_⟩
    cases e with
    | user _ c =>
      cases c with
      | openPassive _ => rfl
      | openActive _ _ _ => rfl
      | _ => simp at hfm
    | _ => simp at hfm
  unfold connectionLive
  simp [hop, hne]

theorem peerFinSeq_none_of_peerSyn_none {net : Network} {cfg : LocalConfig} (a : Agreed) (p : List Event)
    (hevs : ∀ pe ∈ withPrefix p, EventOk net cfg a pe)
    (hps : peerSyn p = none) :
    peerFinSeq a p = none := by
  have hrs : receiveState a p = none := by
    have haux : ∀ p0, (∀ pe ∈ withPrefix p0, EventOk net cfg a pe) →
        peerSyn p0 = none → receiveState a p0 = none := by
      intro p0
      induction p0 using List.reverseRecOn with
      | nil => intro _ _; rfl
      | append_singleton pre ev ih =>
        intro hevs' hps'
        have hpre_evs : ∀ pe ∈ withPrefix pre, EventOk net cfg a pe := fun pe hpe =>
          hevs' pe (by rw [withPrefix_snoc_uh]; exact List.mem_append_left _ hpe)
        have hev_ok : EventOk net cfg a (pre, ev) :=
          hevs' (pre, ev) (by rw [withPrefix_snoc_uh]; exact List.mem_append_right _ (List.mem_singleton_self _))
        have hps_pre : peerSyn pre = none := by
          unfold peerSyn rxs at hps' ⊢
          rw [List.filterMap_append, List.find?_append] at hps'
          cases h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) with
          | none => rfl
          | some _ => rw [h0] at hps'; simp at hps'
        have hpre_none := ih hpre_evs hps_pre
        unfold receiveState
        rw [withPrefix_snoc_uh, List.foldl_append]
        change receiveStep a (receiveState a pre) (pre, ev) = none
        rw [hpre_none]
        cases ev with
        | received r =>
          unfold receiveStep
          have hnot : (r.d.action == .process && r.seg.isSyn) = false := by
            unfold peerSyn rxs at hps'
            rw [List.filterMap_append, List.find?_append] at hps'
            have h0 : (List.filterMap Event.rx? pre).find? (fun x => x.seg.isSyn && x.d.action == .process) = none := hps_pre
            rw [h0] at hps'
            simp only [Option.none_or, List.filterMap_cons, Event.rx?, List.filterMap_nil,
              List.find?_cons] at hps'
            cases h1 : (r.seg.isSyn && r.d.action == .process) with
            | true => rw [h1] at hps'; cases hps'
            | false => rw [Bool.and_comm]; exact h1
          have hnot_proc : r.d.action ≠ .process := by
            intro hact
            have hsyn := isSyn_of_process_of_peerSyn_none hev_ok (by rw [hps_pre]; simp) hact
            simp [hact, hsyn] at hnot
          have hntaken : r.taken = false := by
            unfold Rx.taken
            cases h2 : (r.d.action == .process) with
            | false => simp
            | true => exact False.elim (hnot_proc (beq_iff_eq.mp h2))
          unfold receiveArrival
          simp [hntaken]
        | _ => rfl
    exact haux p hevs hps
  unfold peerFinSeq; rw [hrs]; rfl

theorem receivedStream_le_rcvdData_of_trace {Message : Type} {a : Agreed}
    {tr : List (Entry Message)} (hrd : ReceiveDataOk a tr) :
    (receivedStream tr).length ≤ rcvdData a (proj tr) := by
  have hrcvd_mono : ∀ p1 p2, rcvdData a p1 ≤ rcvdData a (p1 ++ p2) := by
    intro p1 p2
    unfold rcvdData
    have haux : ∀ acc xs ys, withPrefixAux acc (xs ++ ys) =
        withPrefixAux acc xs ++ withPrefixAux (acc ++ xs) ys := by
      intro acc xs ys
      induction xs generalizing acc with
      | nil => simp [withPrefixAux]
      | cons a t ih => simp [withPrefixAux, ih (acc ++ [a]), List.append_assoc]
    have hwp : withPrefix (p1 ++ p2) = withPrefix p1 ++ withPrefixAux p1 p2 := by
      unfold withPrefix; simpa using haux [] p1 p2
    rw [hwp, List.map_append, List.sum_append]; omega
  induction tr using List.reverseRecOn with
  | nil => simp [receivedStream]
  | append_singleton pre e ih =>
    have hpre : ReceiveDataOk a pre := fun pe hpe =>
      hrd pe (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_left _ hpe)
    have he := hrd (pre, e) (by rw [TcpLayerUser.prefixes_snoc]; exact List.mem_append_right _ List.mem_cons_self)
    cases e with
    | user t c =>
      cases c with
      | receive d =>
        rw [receivedStream_snoc_receive, List.length_append, proj_snoc_none _ _ rfl]
        exact he.1
      | close =>
        rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_append]
        exact Nat.le_trans (ih hpre) (hrcvd_mono _ _)
      | _ =>
        rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_snoc_none _ _ rfl]
        exact ih hpre
    | _ =>
      rw [receivedStream_snoc_nonReceive _ (fun _ _ h => by cases h), proj_append]
      exact Nat.le_trans (ih hpre) (hrcvd_mono _ _)

/-! ## `ringByteAt`, `ringBytes`, `tcpOcts`, and `recv_early_bytes` helpers -/

theorem tcpOcts_length (xs : List U8) : (tcpOcts xs).length = xs.length :=
  List.length_map _

theorem tcpOcts_getD (xs : List U8) (i : Nat) (hi : i < xs.length) :
    (tcpOcts xs).getD i 0 = UInt8.ofNat (xs.getD i 0#u8).val := by
  have hi' : i < (tcpOcts xs).length := by rw [tcpOcts_length]; exact hi
  rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hi]
  simp [tcpOcts]

theorem ringByteAt_eq_of_ringBytes_getElem? {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (hwf : RingWf lw r)
    {k : Nat} (hk : k < r.len.val) :
    (ringBytes lw r)[k]? = some ((lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8) ∧
    (tcpOcts (ringBytes lw r)).getD k 0 = ringByteAt lw r k := by
  have hcap_pos : 0 < (lw.view r.storage).length := by have := hwf.2.1; omega
  have hcap_ne : (lw.view r.storage).length ≠ 0 := by omega
  have hlen : (ringBytes lw r).length = r.len.val := ringSlice_length _ _ _ hcap_pos
  have hmod : (r.start.val + k) % (lw.view r.storage).length < (lw.view r.storage).length :=
    Nat.mod_lt _ hcap_pos
  have hget : (ringBytes lw r)[k]? = some ((lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8) := by
    unfold ringBytes
    rw [ringSlice_getElem? hcap_pos hk, List.getD_eq_getElem _ _ hmod, List.getElem?_eq_getElem hmod]
  refine ⟨hget, ?_⟩
  rw [tcpOcts_getD _ _ (by rw [hlen]; exact hk)]
  unfold ringByteAt
  simp only [hcap_ne, ↓reduceIte]
  have hgd : (ringBytes lw r).getD k 0#u8 =
      (lw.view r.storage).val.getD ((r.start.val + k) % (lw.view r.storage).length) 0#u8 := by
    rw [List.getD_eq_getElem?_getD, hget]; rfl
  rw [hgd]

theorem ringByteAt_consume_early {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r r' : ring.Ring B) (n d : Nat)
    (hcap_pos : 0 < (lw.view r.storage).length)
    (hn_le : n ≤ r.len.val)
    (hst : r'.storage = r.storage)
    (hstart : r'.start.val = (r.start.val + n) % (lw.view r.storage).length)
    (hlen : r'.len.val = r.len.val - n) :
    ringByteAt lw r' (r'.len.val + d) = ringByteAt lw r (r.len.val + d) := by
  unfold ringByteAt
  rw [hst]
  have hne : (lw.view r.storage).length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  congr 1; congr 1; congr 1
  rw [hstart, hlen]
  set cap := (lw.view r.storage).length
  have h1 : ((r.start.val + n) % cap + (r.len.val - n + d)) % cap =
      ((r.start.val + n) + (r.len.val - n + d)) % cap := by
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  rw [h1]
  congr 1; omega

/-! ## `SlotSome` & host-step invariant helpers (`ClockInv`, `HostQueueInv`, `NotBeforeInv`, `DueInv`, `hostRefused`) -/

theorem slotSome_of_row_some {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {i : Usize} {row : conn.Conn Bf Rn}
    (hcnt_ex : ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n)
    (hrow : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i = ok (some row)) :
    SlotSome mem s i row := by
  obtain ⟨n, hcnt⟩ := hcnt_ex
  refine ⟨n, hcnt, ?_, hrow⟩
  by_contra hnot
  have hnone := laws.rows.2.2.1 s.rows n i hcnt (by omega)
  rw [hrow] at hnone
  cases TcpLayerArrive.ok_inj hnone

theorem slotSome_update_iff {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow}
    {s s' : Tcp M Bf Rn Rw Ow} {i0 : Usize} {row0' : conn.Conn Bf Rn}
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ i, i ≠ i0 →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i0 = ok (some row0'))
    (i : Usize) (row : conn.Conn Bf Rn) :
    SlotSome mem s' i row ↔
      (i = i0 ∧ row = row0' ∧ ∃ n, mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows = ok n ∧ i0.val < n.val) ∨
      (i ≠ i0 ∧ SlotSome mem s i row) := by
  constructor
  · rintro ⟨n, hc, hlt, hr⟩
    rw [hcnt] at hc
    by_cases heq : i = i0
    · subst heq
      rw [hat] at hr
      obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr)
      exact Or.inl ⟨rfl, rfl, n, hc, hlt⟩
    · rw [hother i heq] at hr
      exact Or.inr ⟨heq, n, hc, hlt, hr⟩
  · rintro (⟨rfl, rfl, n, hc, hlt⟩ | ⟨hne, n, hc, hlt, hr⟩)
    · exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
    · exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hother i hne]; exact hr⟩

theorem outstanding_una_true (st : SndState) (u m : Nat)
    (hiss : st.iss.isSome = true) (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  unfold outstanding
  rw [hiss, Bool.true_and, TcpProtoSpec.SendStream.inRange32_toNat, huna, hnxt]
  have hzero : (UInt32.ofNat u - UInt32.ofNat u).toNat = 0 := by
    change ((UInt32.ofNat u).toBitVec - (UInt32.ofNat u).toBitVec).toNat = 0; simp
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    have h1 : m % 4294967296 = (u + (m - u)) % 4294967296 := by congr 1; omega
    omega
  rw [hzero, hsub]; simp [hlt]

theorem retrans_rto_snoc_dataUser {Message : Type}
    (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) {e : Entry Message}
    (he : IsDataUserEntry e) :
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      stalledSince a (tr ++ [e]) y = stalledSince a tr y) ∧
    (∀ y, outstanding (sndState a (proj tr)) y = true →
      probeTransmissions a (tr ++ [e]) y = probeTransmissions a tr y) ∧
    (∀ y k, outstanding (sndState a (proj tr)) y = true →
      sameStall a tr y k tr.length → sameStall a (tr ++ [e]) y k (tr ++ [e]).length) ∧
    rtoAfter p a (tr ++ [e]) = rtoAfter p a tr ∧
    (∀ y, lastSend p a (tr ++ [e]) y = lastSend p a tr y) := by
  have hproj : proj (tr ++ [e]) = proj tr := proj_snoc_dataUser tr he
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro y hout
    unfold stalledSince
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj, hout]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  · intro y hout
    unfold probeTransmissions
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only; rw [hproj, hout]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp
  · intro y k hout ⟨hk, hmid, hrx⟩
    have hlen : (tr ++ [e]).length = tr.length + 1 := by simp
    refine ⟨by omega, fun l hl1 hl2 => ?_, fun l r m hl1 hl2 hl => ?_⟩
    · have htake_end : proj ((tr ++ [e]).take (tr ++ [e]).length) = proj tr := by
        rw [List.take_length, hproj]
      rw [htake_end]
      rcases Nat.lt_or_eq_of_le (show l ≤ tr.length + 1 by omega) with hlt | heq
      · have hle : l ≤ tr.length := by omega
        rw [List.take_append_of_le_length hle]
        have := hmid l hl1 hle
        rw [List.take_length] at this; exact this
      · rw [heq, ← hlen, List.take_length, hproj]
        exact ⟨hout, rfl⟩
    · have hlt : l < tr.length := by
        by_contra hge
        have heq : l = tr.length := by omega
        subst heq; simp at hl
        rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases hl
      rw [List.getElem?_append_left hlt] at hl
      rw [List.take_append_of_le_length (Nat.le_of_lt hlt), List.take_append_of_le_length (by omega)]
      exact hrx l r m hl1 hlt hl
  · unfold rtoAfter
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
      (simp only [rtoStep, hproj]; cases established a (proj tr) <;> simp)
  · intro y
    unfold lastSend
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    dsimp only
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl

theorem urgentEndOffset_snoc_refused {Message : Type} (tr : List (Entry Message))
    (t : Nat) (c : UserCall) (w : CallError) :
    urgentEndOffset (tr ++ [.refused t c w]) = urgentEndOffset tr := by
  unfold urgentEndOffset
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem tcpTopRel_snoc_hostRefused {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hrel : TcpTopRel mem laws config key s l h)
    (now now1 : U64) (q : HostQ)
    (err : fictionet_interface_streams.tcp.TcpError) (why : CallError)
    (out' : Slice U8) (nm : Nat)
    (hnow1 : now1.val = max now.val s.clock.val)
    (herr : tcpErrorMatches err why)
    (hask_call : ∃ c, tcpReading.above (ups h) (.call q) = .call nm c)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hrows_eq : (∀ i, mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∨
      (∃ i0 row0, SlotSome mem s i0 row0 ∧ row0.state = .Closed ∧
        (∀ i, i ≠ i0 → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
          mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i) ∧
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i0 =
          ok (some { row0 with now := if now1 > row0.now then now1 else row0.now }))) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .hostRefused t (tcpReading.above (ups h) (.call q)) why
    TcpTopRel mem laws config key s' (l ++ [ev])
      (h ++ [.above (.call q), .up (.answer (.Refused err, out'))]) ∧
    r.At t [ev] ∧ OnTime r l [ev] t t := by
  intro r t ev
  have ht_eq : now1.val = t := by
    rw [hnow1, hrel.clock_inv.clock_eq]; rfl
  obtain ⟨hkept', hat'⟩ := kept_snoc_hostRefused hrel.kept now q err why out' nm herr hask_call
  have hontime' := onTime_snoc_hostRefused (receiveBytes := config.receive_bytes) (key := key) (l := l)
    now (tcpReading.above (ups h) (.call q)) why
  have hto_eq : toHostLog (l ++ [ev]) = toHostLog l := by
    rw [toHostLog_append]; simp [ev, toHostLog]
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) rfl
  have hslot_rel : ∀ i row', SlotSome mem s' i row' →
      SlotSome mem s i row' ∨
      (∃ row0, SlotSome mem s i row0 ∧ row0.state = .Closed ∧
        row' = { row0 with now := if now1 > row0.now then now1 else row0.now }) := by
    intro i row' hs'
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs'; rw [hcnt] at hc; rw [hall i] at hr; exact ⟨n, hc, hlt, hr⟩
    · rw [slotSome_update_iff hcnt hother hat0] at hs'
      rcases hs' with ⟨rfl, rfl, _⟩ | ⟨_, hs⟩
      · right; exact ⟨row0, hslot0, hcl0, rfl⟩
      · left; exact hs
  have hslot_fwd : ∀ i row, SlotSome mem s i row →
      SlotSome mem s' i row ∨
      (row.state = .Closed ∧
        SlotSome mem s' i { row with now := if now1 > row.now then now1 else row.now }) := by
    intro i row hs
    rcases hrows_eq with hall | ⟨i0, row0, hslot0, hcl0, hother, hat0⟩
    · left; obtain ⟨n, hc, hlt, hr⟩ := hs; exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hall i]; exact hr⟩
    · by_cases heq : i = i0
      · subst heq
        obtain ⟨n, hc, hlt, hr⟩ := hs
        obtain ⟨_, _, _, hr0⟩ := hslot0
        rw [hr0] at hr; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr)
        right; exact ⟨hcl0, n, by rw [hcnt]; exact hc, hlt, hat0⟩
      · left; obtain ⟨n, hc, hlt, hr⟩ := hs
        exact ⟨n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have hclock'_clean : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine ⟨hkey.trans hrel.clock_inv.key_eq, hkept'.allowed.2.2.2,
      by rw [hclk, ht_eq, hlat'],
      fun e he ta hta => ?_,
      by rw [howed]; exact hrel.clock_inv.owed_cap_pos,
      by rw [howed]; exact hrel.clock_inv.owed_cap_ok,
      by rw [howed, hlen]; exact hrel.clock_inv.owed_len_le,
      by rw [howed, hstart]; exact hrel.clock_inv.owed_start_lt,
      fun n hc hpos => by rw [hturn]; exact hrel.clock_inv.turn_bound n (hcnt ▸ hc) hpos,
      fun hne => by
        rw [hclk, hda, hnow1]
        have := hrel.clock_inv.deferred_clock (hdm ▸ hne); omega,
      fun i row' hs' => ?_⟩
    · rw [hto_eq] at he
      have := hrel.clock_inv.host_time_le e he ta hta
      rw [hclk, hnow1]; omega
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · have := hrel.clock_inv.row_now_le i row' hs; rw [hclk, hnow1]; omega
      · have := hrel.clock_inv.row_now_le i row0 hs0
        rw [hclk]; dsimp only
        by_cases hgt : now1 > row0.now
        · simp [hgt]
        · have : ¬ row0.now.val < now1.val := hgt; simp [hgt]; omega
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hrel.host_queue.owed_match
    obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hrel.host_queue.pending_reports_match
    refine ⟨⟨ost, owedState_snoc_hostRefused t _ why host, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, by rw [hdm, hlen]; exact hrel.host_queue.deferred_owed_imp,
      by rw [hdm]; exact hrel.host_queue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hrel.host_queue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_hostRefused t _ why hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
      · exact ⟨i, row, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
      · exact ⟨i, _, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i row' ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hab_r i row' ends seqNo tos hop ts_p ts_v ts_e hs hrst
      · exact hab_r i row0 ends seqNo tos hop ts_p ts_v ts_e hs0 hrst
    · rintro ⟨i, row', hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i row' hs' with hs | ⟨row0, _, hcl0, rfl⟩
      · exact hrel.host_queue.deferred_rows_sync ⟨i, row', hs, hne, hdef⟩
      · exact absurd hcl0 hne
    · intro i row' hs' hne hdef
      rw [hda]
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact List.mem_append_left _ (hrel.host_queue.deferred_row_logged i row' hs hne hdef)
      · exact absurd hcl0 hne
    · intro hrf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row' hs
      · exact hrel.host_queue.reports_owed_sound (hrep ▸ hrf) i row0 hs0
    · intro hadvf i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row' hs
      · exact hrel.host_queue.advice_owed_sound (hadv ▸ hadvf) i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hpend_p i row' hs
      · exact hpend_p i row0 hs0
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, row, hs, hnm, hmem⟩
        rcases hslot_fwd i row hs with hs' | ⟨_, hs'⟩
        · exact ⟨i, row, hs', hnm, hmem⟩
        · exact ⟨i, _, hs', hnm, hmem⟩
      · rintro ⟨i, row', hs', hnm, hmem⟩
        rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
        · exact ⟨i, row', hs, hnm, hmem⟩
        · exact ⟨i, row0, hs0, hnm, hmem⟩
  obtain ⟨cs, hreads, hrows, hnb, hdue⟩ := hrel.witness
  have hmatch_iff : ∀ i row' inc, RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i row') row' inc ↔
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row') row' inc := by
    intro i row' inc
    constructor
    · intro hm
      exact { hm with
        in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
    · intro hm
      exact { hm with
        in_names := by rw [hto_eq]; exact hm.in_names
        listen_sync := fun hst => by
          have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
        syn_recv_listen_carried := fun hst hop htw => by
          simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }
  have hact_iff : ∀ i row' inc, ActiveRowInc mem laws s' cs (l ++ [ev]) i row' inc ↔
      ActiveRowInc mem laws s cs l i row' inc := by
    intro i row' inc
    constructor
    · rintro ⟨hs', hne, hgl, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨hs, hne, hgl, (hmatch_iff i row' inc).mp hm⟩
      · exact absurd hcl0 hne
    · rintro ⟨hs, hne, hgl, hm⟩
      rcases hslot_fwd i row' hs with hs' | ⟨hcl0, _⟩
      · exact ⟨hs', hne, hgl, (hmatch_iff i row' inc).mpr hm⟩
      · exact absurd hcl0 hne
  have howns_iff : ∀ nm' inc, ActiveRowOwns mem laws s' (l ++ [ev]) nm' inc ↔
      ActiveRowOwns mem laws s l nm' inc := by
    intro nm' inc
    constructor
    · rintro ⟨i, row', hs', hne, hnm, hm⟩
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact ⟨i, row', hs, hne, hnm,
          { hm with
            in_names := by have h1 := hm.in_names; rw [hto_eq] at h1; exact h1
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq] at h1; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
    · rintro ⟨i, row, hs, hne, hnm, hm⟩
      rcases hslot_fwd i row hs with hs' | ⟨hcl0, _⟩
      · exact ⟨i, row, hs', hne, hnm,
          { hm with
            in_names := by rw [hto_eq]; exact hm.in_names
            listen_sync := fun hst => by have h1 := hm.listen_sync hst; rw [hto_eq]; exact h1
            syn_recv_listen_carried := fun hst hop htw => by
              simpa only [hto_eq] using hm.syn_recv_listen_carried hst hop htw }⟩
      · exact absurd hcl0 hne
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs := by
    rw [hto_eq]; exact hreads
  have hrows' : RowsInv mem laws config key s' cs (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i row' g hs' hnm
      rw [hto_eq] at hnm
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.gen_mono i row' g hs hnm
      · exact hrows.gen_mono i row0 g hs0 hnm
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.cold_mask_sound i row' hs
      · exact hrows.cold_mask_sound i row0 hs0
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_reset i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs' hne
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.live_no_close_report i row' hs hne
      · exact absurd hcl0 hne
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.rx_shift_eq i row' hs
      · exact hrows.rx_shift_eq i row0 hs0
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.retrans_limits_wf i row' hs
      · exact hrows.retrans_limits_wf i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.syn_una_iss_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.ts_offset_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.receive_shift_sync i row' hs hft
      · rw [hcl0] at hft; cases hft
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hrows.pre_sync_clean i row' hs
      · exact hrows.pre_sync_clean i row0 hs0
    · intro i row' hs' hft
      rcases hslot_rel i row' hs' with hs | ⟨_, _, hcl0, rfl⟩
      · exact hrows.send_max_le_buf i row' hs hft
      · rw [hcl0] at hft; cases hft
    · rw [hto_eq]; exact hrows.reopen_no_syn_data
    · rw [hto_eq]; exact hrows.listen_start_clean
    · rw [hto_eq]; exact hrows.all_syns_ws
    · intro i row' hs'
      rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, hcl0, rfl⟩
      · simpa only [hmatch_iff] using hrows.slot_wf i row' hs
      · have hwf := hrows.slot_wf i row0 hs0
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          (fun hst => by change row0.state = .Listen at hst; rw [hcl0] at hst; cases hst),
          (fun hft => by change HasFourTuple row0.state at hft; rw [hcl0] at hft; cases hft)⟩
    · intro nm' hnm inc hinc hno
      have hnm_l : nm' ∈ names (toHostLog l) := by rwa [hto_eq] at hnm
      have hno_l : ¬ ActiveRowOwns mem laws s l nm' inc := fun ho => hno ((howns_iff nm' inc).mpr ho)
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock'_clean hreads'
        (by rw [hto_eq]; exact hrows.reopen_no_syn_data)
        (by rw [hto_eq]; exact hrows.listen_start_clean) hnm hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
        · rw [hcl] at hf2; cases hf2
      · rw [hcl] at hf1; cases hf1
    · intro i j r1 r2 hne hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with h1 | ⟨_, _, hcl, rfl⟩
      · rcases hslot_rel j r2 hs2 with h2 | ⟨_, _, hcl, rfl⟩
        · exact hrows.unique_listen i j r1 r2 hne h1 h2 hl1 hl2
        · rw [hcl] at hl2; cases hl2
      · rw [hcl] at hl1; cases hl1
    · intro i row' inc hact hftw
      exact hrows.reopen_saved_sync i row' inc ((hact_iff i row' inc).mp hact) hftw
  have hnb' : NotBeforeInv mem laws s' cs (l ++ [ev]) := by
    refine ⟨fun i row' inc hact => hnb.rto_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hnb.persist_floor i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hnb.persist_at_una i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hnb.time_wait_exact i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' hs' hne => ?_,
      fun i row' hs' hcl => ?_,
      fun i row' hs' hidle => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_,
      fun i row' hs' => ?_⟩
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.time_wait_only i row' hs hne
      · exact hnb.time_wait_only i row0 hs0 hne
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.user_timeout_valid i row' hs hcl
      · exact hnb.user_timeout_valid i row0 hs0 hcl
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_positive_and_eligible i row' hs hidle
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible i row0 hs0 hidle
        refine ⟨hel, t_arm, ?_, hlt⟩
        dsimp only; by_cases hgt : now1 > row0.now
        · have : row0.now.val < now1.val := hgt; simp [hgt]; omega
        · simp [hgt]; exact hta
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.idle_deadlines_exact i row' hs
      · exact hnb.idle_deadlines_exact i row0 hs0
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.rtt_min_floor i row' hs
      · exact hnb.rtt_min_floor i row0 hs0
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hnb.timers_wake_eq i row' hs
      · exact hnb.timers_wake_eq i row0 hs0
  have hdue' : DueInv mem laws s' cs (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    refine ⟨fun i row' inc hact => hdue.owed_conn_replies i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact => hdue.active_open_syn_due i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc idx rx hact hidx hneeds hno => ?_,
      fun i row' inc t0 hact heo => ?_,
      fun i row' inc b hact hpw hpos => ?_,
      fun i row' inc hact hfq => ?_,
      fun i row' inc hact => hdue.fin_queued_ready i row' inc ((hact_iff i row' inc).mp hact),
      fun i row' inc hact hft hne hpos heq => ?_,
      fun i row' hs' hrst => ?_,
      fun i row' inc hact hnp => by
        rw [hrep]; exact hdue.pending_report_pullable i row' inc ((hact_iff i row' inc).mp hact) hnp⟩
    · obtain ⟨h1, h2, h3, hor⟩ := hdue.ack_deadline_armed i row' inc idx rx ((hact_iff i row' inc).mp hact) hidx hneeds hno
      refine ⟨h1, h2, h3, ?_⟩
      rcases hor with a | ⟨b1, b2, hdef⟩ | c
      · exact Or.inl a
      · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
      · exact Or.inr (Or.inr c)
    · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i row' inc t0 ((hact_iff i row' inc).mp hact) heo
      refine ⟨h1, ?_⟩
      rcases hor with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · obtain ⟨ha, hb⟩ := hdue.zwp_armed i row' inc b ((hact_iff i row' inc).mp hact) hpw hpos
      refine ⟨fun heq => ?_, fun hlt => ?_⟩
      · rcases ha heq with x | y | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
      · rcases hb hlt with x | y | z
        · exact Or.inl x
        · exact Or.inr (Or.inl y)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · rcases hdue.fin_queued_progress i row' inc ((hact_iff i row' inc).mp hact) hfq with a | b | c | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · rcases hdue.unsent_progress i row' inc ((hact_iff i row' inc).mp hact) hft hne hpos heq with a | b | c
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · rcases hslot_rel i row' hs' with hs | ⟨row0, hs0, _, rfl⟩
      · exact hdue.pending_reset_tracked i row' hs hrst
      · exact hdue.pending_reset_tracked i row0 hs0 hrst
  exact ⟨⟨hkept', hclock'_clean, hqueue', ⟨cs, hreads', hrows', hnb', hdue'⟩⟩, hat', hontime'⟩

/-- Shared host-step preservation for live `call_send` and `call_receive`
(both `Ok` and `Refused` branches), returning `Allowed`, all 4 `TcpTopInv`
components (`ClockInv`, `HostQueueInv`, `HostReads`, `RowsInv`, `NotBeforeInv`,
`DueInv`), and `OnTime`. -/
theorem live_dataUser_step_invs {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {cs : Nat → List (Inc Msg)}
    (hclock : ClockInv mem laws config.receive_bytes key s l)
    (hqueue : HostQueueInv mem laws s l)
    (hreads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hrows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdue : DueInv mem laws s cs l)
    (now now1 : U64) (nm : fictionet_interface_streams.tcp.TcpName)
    (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (last : Inc Msg)
    (e : Entry Msg)
    (he : IsDataUserEntry e)
    (hnow1 : now1.val = max now.val s.clock.val)
    (ht_e : e.time = (tcpHostForm config.receive_bytes key).clock l now)
    (hslot : SlotSome mem s nm.row row)
    (hgen : row.generation = nm.generation)
    (hne_cl : row.state ≠ .Closed)
    (hcs_nm : cs (tcpNameId nm) = init ++ [last])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (tcpNameId nm) row last)
    (hclk : s'.clock = now1)
    (howed : s'.owed = s.owed) (hstart : s'.owed_start = s.owed_start) (hlen : s'.owed_len = s.owed_len)
    (hkey : s'.key = s.key) (hturn : s'.turn = s.turn) (hrep : s'.reports_owed = s.reports_owed)
    (hadv : s'.advice_owed = s.advice_owed)
    (hdm : s'.deferred_mask = s.deferred_mask) (hda : s'.deferred_at = s.deferred_at)
    (hcnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hother : ∀ i, i ≠ nm.row →
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows i)
    (hat : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows nm.row = ok (some row'))
    (hr_state : row'.state = row.state)
    (hr_gen : row'.generation = row.generation)
    (hr_ends : row'.ends = row.ends)
    (hr_bound : row'.bound = row.bound)
    (hr_agreed : row'.agreed = row.agreed)
    (hr_ts_offset : row'.send_cold.ts_offset = row.send_cold.ts_offset)
    (hr_timers : row'.timers = row.timers)
    (hr_reset : row'.reset = row.reset)
    (hr_reports : row'.reports = row.reports)
    (hr_retrans : row'.retrans = row.retrans)
    (hr_reopen : row'.reopen = row.reopen)
    (hr_ka_at : row'.keep_alive_at = row.keep_alive_at)
    (hr_ut_at : row'.user_timeout_at = row.user_timeout_at)
    (hr_ut_ms : row'.user_timeout_ms = row.user_timeout_ms)
    (hr_ka_ms : row'.keep_alive_ms = row.keep_alive_ms)
    (hr_probes : row'.probes_unanswered = row.probes_unanswered)
    (hr_now : row'.now = if now1 > row.now then now1 else row.now)
    (hr_def : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hr_owes : row.owes = true → row'.owes = true)
    (hr_ack : row.ack_owed = true → row'.ack_owed = true)
    (hr_idle_eq : IdleEligibleOrUserTimeoutActive row → IdleEligibleOrUserTimeoutActive row')
    (hr_iss : row'.send.iss = row.send.iss)
    (hr_una : row'.send.una = row.send.una)
    (hr_next : row'.send.next = row.send.next)
    (hr_max : row'.send.max = row.send.max)
    (hr_fin : row'.send.fin = row.send.fin)
    (hr_rto : row'.rtt.rto = row.rtt.rto)
    (hr_idle_exact :
      row'.timers.idle.val = min row'.keep_alive_at.val row'.user_timeout_at.val ∧
      (row'.keep_alive_ms = seq.FAR → row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.Off →
        row'.keep_alive_at = seq.FAR ∧
        row'.user_timeout_at = seq.FAR ∧
        row'.keep_alive_owed = conn.KeepAlive.No) ∧
      (row'.idle = conn.Idle.On →
        row'.keep_alive_at.val = keepAliveDeadline row' ∧
        row'.user_timeout_at.val = userTimeoutDeadline row'))
    (hr_rtt_min : 1000 ≤ row'.rtt_config.minimum.val ∧
      row'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 })
    (hr_sbuf_le : row.send.buffer.len.val ≤ row'.send.buffer.len.val)
    (hr_zwp : 0 < row'.send.buffer.len.val → 0 < row.send.buffer.len.val ∨ row'.owes = true)
    (hr_cold : ColdMaskSound row')
    (hr_rxsh : tcpShiftFor ((bufLaw laws).view row'.recv.buffer.storage).length =
      tcpShiftFor config.receive_bytes.val)
    (hr_rbuf_cap : ((bufLaw laws).view row'.recv.buffer.storage).length =
      ((bufLaw laws).view row.recv.buffer.storage).length)
    (hr_presync :
      (row'.state = .Closed →
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .Listen →
        row'.send.fin = conn.Fin.None ∧ row'.recv.fin = false ∧
        row'.recv.buffer.len = 0#usize ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824) ∧
      (row'.state = .SynSent →
        row'.recv.fin = false ∧ row'.recv.buffer.len = 0#usize ∧
        row'.send.max.val ≤ row'.send.iss.val + 1 ∧
        row'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        row'.recv.early.len = 0#usize))
    (hr_maxbuf : HasFourTuple row'.state →
      row'.send.max.val ≤ textStart row' + row'.send.buffer.len.val +
        (match row'.send.fin with | .Sent at' => if row'.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hlast_ok : ∀ net, network last.pair = some net →
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        last.agreed (entries (last.carried ++ last.own) ++ [e]) last.start.isReopened)
    (hr_match' :
      let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (tcpNameId nm) row'
        { last with own := last.own ++ [.entry e] })
    (hr_slot_wf' :
      RingWf (bufLaw laws) row'.recv.buffer ∧
      RingWf (bufLaw laws) row'.send.buffer ∧
      config.receive_bytes.val ≤ ((bufLaw laws).view row'.recv.buffer.storage).length ∧
      config.send_bytes.val ≤ ((bufLaw laws).view row'.send.buffer.storage).length ∧
      config.runs.val ≤ ((runsLaw laws).view row'.recv.early.rows).length ∧
      config.runs.val ≤ ((runsLaw laws).view row'.sacked.rows).length ∧
      TcpLayerSackInv.SackBoardInv (runsLaw laws) row' ∧
      TcpLayerSackInv.RunsInv (runsLaw laws) row'.recv.early row'.recv.next.val
        (min row'.recv.edge.val
          (row'.recv.next.val +
            (((bufLaw laws).view row'.recv.buffer.storage).length - row'.recv.buffer.len.val))) ∧
      row'.ack_delay_ms.val ≤ 200 ∧
      row'.challenge.count.val ≤ row'.challenge.limit.val ∧
      (row'.keep_alive_ms = seq.FAR ∨
        (1 ≤ row'.keep_alive_ms.val ∧ row'.keep_alive_ms.val ≤ seq.FAR.val / 4)) ∧
      (row'.user_timeout_ms = seq.FAR ∨
        (1 ≤ row'.user_timeout_ms.val ∧ row'.user_timeout_ms.val ≤ seq.FAR.val / 4)) ∧
      (row'.idle = conn.Idle.Off ↔
        (row'.keep_alive_ms = seq.FAR ∧ row'.user_timeout_ms = seq.FAR)) ∧
      (row'.state = .Closed →
        row'.owes = (match row'.reset with | conn.Reset.None => false | conn.Reset.Owed .. => true) ∧
        row'.timers.wake = seq.FAR ∧
        (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) = 0) ∧
      (row'.state = .Listen →
        row'.timers.wake = seq.FAR ∧
        row'.generation.val > 0) ∧
      (HasFourTuple row'.state →
        seq.CYCLE.val ≤ row'.send.iss.val ∧
        row'.send.iss.val ≤ row'.send.una.val ∧
        row'.send.una.val ≤ row'.send.next.val ∧
        row'.send.next.val ≤ row'.send.max.val ∧
        row'.send.max.val < seq.LIMIT.val ∧
        row'.send.max.val - row'.send.una.val ≤ 1073741826 ∧
        row'.send.window.val ≤ 1073741824 ∧
        row'.send.max_window.val ≤ 1073725440 ∧
        row'.agreed.send_shift.val ≤ 14 ∧
        row'.agreed.receive_shift.val ≤ 14 ∧
        seq.CYCLE.val ≤ row'.recv.irs.val ∧
        row'.recv.irs.val ≤ row'.recv.next.val ∧
        row'.recv.next.val ≤ row'.recv.edge.val ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 1073741824 ∧
        row'.recv.edge.val - row'.recv.next.val ≤ 65535 * 2 ^ row'.agreed.receive_shift.val ∧
        row'.recv.edge.val < seq.LIMIT.val - 1 ∧
        (RttProofs.config row'.rtt_config).Valid ∧
        (RttProofs.tcp row'.rtt).Bounded ∧
        1000 ≤ row'.rtt.rto.val ∧ row'.rtt.rto.val ≤ 60000 ∧
        row'.keep_alive_from.val ≤ row'.now.val ∧
        row'.retrans.una_since.val ≤ row'.now.val ∧
        row'.outstanding_since.val ≤ row'.now.val ∧
        row'.last_heard.val ≤ row'.now.val ∧
        TxChecksumAndMtuOk row' ∧
        CongestionWf row'.congestion row'.cc.cubic ∧
        (∀ at' : U64, row'.send.fin = conn.Fin.Sent at' →
          (row'.send.una.val ≤ at'.val → at'.val = textStart row' + row'.send.buffer.len.val) ∧
          (at'.val < row'.send.una.val → row'.send.buffer.len.val = 0)) ∧
        row'.recv.edge.val - row'.recv.next.val ≤
          ((bufLaw laws).view row'.recv.buffer.storage).length - row'.recv.buffer.len.val ∧
        (row'.retrans.probe_since = seq.FAR ∨ row'.retrans.probe_since.val ≤ row'.now.val) ∧
        row'.generation.val > 0)) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let ev : CallsEv Msg := .host (.conn (tcpNameId nm) ⟨none, none, .entry e⟩)
    let cs' : Nat → List (Inc Msg) := fun n =>
      if n = tcpNameId nm then init ++ [{ last with own := last.own ++ [.entry e] }] else cs n
    r.Allowed (l ++ [ev]) ∧
    ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) ∧
    HostQueueInv mem laws s' (l ++ [ev]) ∧
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ [ev])) cs' ∧
    RowsInv mem laws config key s' cs' (l ++ [ev]) ∧
    NotBeforeInv mem laws s' cs' (l ++ [ev]) ∧
    DueInv mem laws s' cs' (l ++ [ev]) ∧
    OnTime r l [ev] t t := by
  intro r t ev cs'
  let hev : HostEv Msg := .conn (tcpNameId nm) ⟨none, none, .entry e⟩
  let last' : Inc Msg := { last with own := last.own ++ [.entry e] }
  have ht_eq : now1.val = t := by rw [hnow1, hclock.clock_eq]; rfl
  have hto_snoc : toHostLog (l ++ [ev]) = toHostLog l ++ [hev] := by
    rw [toHostLog_append]; rfl
  have hrec_id : slotRecordId nm.row row = tcpNameId nm := by
    unfold slotRecordId; rw [hgen]
  have hrec_id' : slotRecordId nm.row row' = tcpNameId nm := by
    unfold slotRecordId; rw [hr_gen, hgen]
  have hproto_last' : last'.proto = last.proto := by
    show proj (entries (last.carried ++ (last.own ++ [.entry e]))) = proj (entries (last.carried ++ last.own))
    rw [← List.append_assoc, entries_snoc_entry]; exact proj_snoc_dataUser _ he
  have hnames_eq : ∀ n, n ∈ names (toHostLog (l ++ [ev])) ↔ n ∈ names (toHostLog l) := by
    intro n
    rw [hto_snoc, names_append]
    simp only [hev, names, List.mem_append, List.mem_singleton]
    exact ⟨fun hor => hor.elim id (fun heq => heq ▸ hmatch0.in_names), Or.inl⟩
  have hreads' : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog (l ++ [ev])) cs' := by
    rw [hto_snoc]
    have hlast_inc_ok : last'.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig := by
      obtain ⟨net, hnet, hsh, _⟩ :=
        (hreads.1 (tcpNameId nm) hmatch0.in_names).2.2.2.2.2.2.2.2 last (by rw [hcs_nm]; simp)
      refine ⟨net, hnet, fun ev0 hev0 => ?_, ?_⟩
      · simp only [last', List.mem_append, List.mem_singleton] at hev0
        rcases hev0 with h0 | rfl
        · exact hsh ev0 h0
        · rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> trivial
      · show EndpointTraceUntimed _ _ _ _ _ last.agreed
          (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
        rw [← List.append_assoc, entries_snoc_entry]
        exact hlast_ok net hnet
    refine hostReads_snoc_conn_dataUser he hreads hmatch0.in_names hcs_nm ?_ ?_ hlast_inc_ok
    · intro e0 he0 te hte
      have h1 := hclock.host_time_le e0 he0 te hte
      have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
      rw [h2, hnow1]; omega
    · intro hend
      rw [hmatch0.not_ended] at hend
      cases hend
  have hnd' : NonDecreasing (l ++ [ev]) := by
    refine nonDecreasing_snoc (t := t) hclock.non_decreasing
      (fun e0 he0 te hte => time_le_clock_of_mem (receiveBytes := config.receive_bytes) (key := key) now he0 hte) ?_
    intro te hte
    simp only [ev, CallsEv.time, HostEv.time, Ev.time, Option.some.injEq] at hte
    exact hte.symm.trans ht_e
  have hlat' : r.latest (l ++ [ev]) = t :=
    latest_snoc_at (latest_le_clock l now) (by simp only [ev, CallsEv.time, HostEv.time, Ev.time, ht_e]; rfl)
  have hnod_hev : noDeferredReply hev = true := by
    rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
  obtain ⟨ost, host, hlen_o, hrep_o, hnod_o, hab_l, hab_r⟩ := hqueue.owed_match
  obtain ⟨prs, hprs, hnod_p, hpend_p, hmem_p⟩ := hqueue.pending_reports_match
  have hallowed : r.Allowed (l ++ [ev]) :=
    ⟨⟨cs', hreads'⟩, ⟨ost, owedState_snoc_host host hnod_hev⟩,
     ⟨prs, pendingReports_snoc_host hprs⟩, hnd'⟩
  have hslot_rel : ∀ i r0, SlotSome mem s' i r0 →
      (i = nm.row ∧ row' = r0) ∨ (i ≠ nm.row ∧ SlotSome mem s i r0) := by
    intro i r0 hs'
    rw [slotSome_update_iff hcnt hother hat] at hs'
    rcases hs' with ⟨rfl, rfl, _⟩ | ⟨hne, hs⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨hne, hs⟩
  have hslot_at' : SlotSome mem s' nm.row row' := by
    obtain ⟨n, hc, hlt, _⟩ := hslot
    exact ⟨n, by rw [hcnt]; exact hc, hlt, hat⟩
  have hslot_fwd : ∀ i r0, SlotSome mem s i r0 →
      (i = nm.row ∧ r0 = row ∧ SlotSome mem s' nm.row row') ∨
      (i ≠ nm.row ∧ SlotSome mem s' i r0) := by
    intro i r0 hs
    by_cases heq : i = nm.row
    · subst heq
      obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
      rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
      exact Or.inl ⟨rfl, rfl, hslot_at'⟩
    · obtain ⟨n, hc, hlt, hr⟩ := hs
      exact Or.inr ⟨heq, n, by rw [hcnt]; exact hc, hlt, by rw [hother i heq]; exact hr⟩
  have hnow_le' : row'.now.val ≤ now1.val := by
    rw [hr_now]
    have h1 := hclock.row_now_le nm.row row hslot
    by_cases hgt : now1 > row.now
    · simp [hgt]
    · have : ¬ row.now.val < now1.val := hgt; simp [hgt]; omega
  have hnow_mono : row.now.val ≤ row'.now.val := by
    rw [hr_now]
    by_cases hgt : now1 > row.now
    · have : row.now.val < now1.val := hgt; simp [hgt]; omega
    · simp [hgt]
  have hclock' : ClockInv mem laws config.receive_bytes key s' (l ++ [ev]) := by
    refine ⟨hkey.trans hclock.key_eq, hnd', by rw [hclk, ht_eq, hlat'], ?_,
      by rw [howed]; exact hclock.owed_cap_pos,
      by rw [howed]; exact hclock.owed_cap_ok,
      by rw [howed, hlen]; exact hclock.owed_len_le,
      by rw [howed, hstart]; exact hclock.owed_start_lt,
      fun n hc hpos => by rw [hturn]; exact hclock.turn_bound n (hcnt ▸ hc) hpos,
      fun hne => by rw [hclk, hda, hnow1]; have := hclock.deferred_clock (hdm ▸ hne); omega,
      fun i r0 hs' => ?_⟩
    · intro e0 he0 ta hta
      rw [hto_snoc, List.mem_append, List.mem_singleton] at he0
      rcases he0 with he0 | rfl
      · have := hclock.host_time_le e0 he0 ta hta; rw [hclk, hnow1]; omega
      · simp only [hev, HostEv.time, Ev.time, Option.some.injEq] at hta
        have h2 : e.time = now1.val := ht_e.trans ht_eq.symm
        rw [← hta, h2, hclk]
    · rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hclk]; exact hnow_le'
      · have := hclock.row_now_le i r0 hs; rw [hclk, hnow1]; omega
  have hqueue' : HostQueueInv mem laws s' (l ++ [ev]) := by
    refine ⟨⟨ost, owedState_snoc_host host hnod_hev, by rw [hlen]; exact hlen_o,
        by rw [howed, hlen, hstart]; exact hrep_o, hnod_o, ?_, ?_⟩,
      ?_, ?_, by rw [hdm, hlen]; exact hqueue.deferred_owed_imp,
      by rw [hdm]; exact hqueue.deferred_mask_bits,
      fun h0 => by rw [hda]; exact hqueue.deferred_at_far (hdm ▸ h0),
      ?_, ?_, ⟨prs, pendingReports_snoc_host hprs, hnod_p, ?_, ?_⟩⟩
    · intro nm' entry hmem
      obtain ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs, hnm, hrst, hmat⟩ := hab_l nm' entry hmem
      rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
      · subst hieq; subst hreq
        exact ⟨nm.row, row', ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs',
          by rw [hrec_id', ← hrec_id]; exact hnm,
          by rw [hr_reset]; exact hrst, hmat⟩
      · exact ⟨i, r0, ends, seqNo, tos, hop, ts_p, ts_v, ts_e, hs', hnm, hrst, hmat⟩
    · intro i r0 ends seqNo tos hop ts_p ts_v ts_e hs' hrst
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact hab_r nm.row row ends seqNo tos hop ts_p ts_v ts_e hslot (hr_reset ▸ hrst)
      · exact hab_r i r0 ends seqNo tos hop ts_p ts_v ts_e hs hrst
    · rintro ⟨i, r0, hs', hne, hdef⟩
      rw [hdm]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        exact hqueue.deferred_rows_sync ⟨nm.row, row, hslot, hr_state ▸ hne, hr_def ▸ hdef⟩
      · exact hqueue.deferred_rows_sync ⟨i, r0, hs, hne, hdef⟩
    · intro i r0 hs' hne hdef
      rw [hda]
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hrec_id', ← hrec_id]
        exact List.mem_append_left _ (hqueue.deferred_row_logged nm.row row hslot (hr_state ▸ hne) (hr_def ▸ hdef))
      · exact List.mem_append_left _ (hqueue.deferred_row_logged i r0 hs hne hdef)
    · intro hrf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_reports]; exact hqueue.reports_owed_sound (hrep ▸ hrf) nm.row row hslot
      · exact hqueue.reports_owed_sound (hrep ▸ hrf) i r0 hs
    · intro hadvf i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [hr_retrans]; exact hqueue.advice_owed_sound (hadv ▸ hadvf) nm.row row hslot
      · exact hqueue.advice_owed_sound (hadv ▸ hadvf) i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
      · subst hieq; subst hreq
        rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports],
            hr_reports]
        exact hpend_p nm.row row hslot
      · exact hpend_p i r0 hs
    · intro nm' rep
      rw [hmem_p nm' rep]
      constructor
      · rintro ⟨i, r0, hs, hnm, hmem⟩
        rcases hslot_fwd i r0 hs with ⟨hieq, hreq, hs'⟩ | ⟨_, hs'⟩
        · rw [hieq, hreq] at hnm; rw [hreq] at hmem
          exact ⟨nm.row, row', hs', by rw [hrec_id', ← hrec_id]; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]]; exact hmem⟩
        · exact ⟨i, r0, hs', hnm, hmem⟩
      · rintro ⟨i, r0, hs', hnm, hmem⟩
        rcases hslot_rel i r0 hs' with ⟨hieq, hreq⟩ | ⟨_, hs⟩
        · rw [hieq, ← hreq] at hnm; rw [← hreq] at hmem
          exact ⟨nm.row, row, hslot, by rw [hrec_id, ← hrec_id']; exact hnm,
            by rw [show rowPendingReports row' = rowPendingReports row from by unfold rowPendingReports; rw [hr_reports]] at hmem; exact hmem⟩
        · exact ⟨i, r0, hs, hnm, hmem⟩
  -- Helper: `RowMatchesInc` preservation for untouched slots `i ≠ nm.row`
  have hother_id_ne : ∀ (i : Usize) (r0 : conn.Conn Bf Rn), i ≠ nm.row → slotRecordId i r0 ≠ tcpNameId nm := by
    intro i r0 hne heq
    have h1 : ({ row := i, generation := r0.generation } : fictionet_interface_streams.tcp.TcpName) = nm :=
      tcpNameId_inj heq
    exact hne (congrArg fictionet_interface_streams.tcp.TcpName.row h1)
  have hmatch_other : ∀ i r0 inc, i ≠ nm.row →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ [ev]) (slotRecordId i r0) r0 inc := by
    intro i r0 inc hne hm
    refine { hm with
      in_names := (hnames_eq _).mpr hm.in_names
      listen_sync := fun hst => by
        obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hm.listen_sync hst
        have hsub_eq : subLog (slotRecordId i r0) (toHostLog (l ++ [ev])) = subLog (slotRecordId i r0) (toHostLog l) := by
          rw [hto_snoc, TcpLayerTopRecoverable.subLog_append]
          have hne_id : tcpNameId nm ≠ slotRecordId i r0 := (hother_id_ne i r0 hne).symm
          simp [subLog, hev, hne_id]
        refine ⟨h1, h2, h3, ?_, h5, by rw [hsub_eq]; exact h6⟩
        rw [hto_snoc, awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
          ⟨none, none, .entry e⟩
          (by rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl)]
        exact h4
      syn_recv_listen_carried := fun hst hop htw => by
        have hno : (Ev.entry e).isOpen = false := by
          rcases he with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
        simpa only [hto_snoc, hev,
          awaitsAt_snoc_nonOpen (slotRecordId i r0) (tcpNameId nm) (toHostLog l)
            ⟨none, none, .entry e⟩ hno] using hm.syn_recv_listen_carried hst hop htw }
  have hreop_clean' : ∀ nm' ∈ names (toHostLog (l ++ [ev])), ∀ inc ∈ cs' nm',
      ∀ y m, inc.carried = [.entry (.received y m)] →
        y.d.queued = [] ∧ y.seg.header.flags.fin = false := by
    intro nm' hnm' inc hinc y m hcar
    have hnm_l := (hnames_eq nm').mp hnm'
    by_cases heq : nm' = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.reopen_no_syn_data _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) y m hcar
      · exact hrows.reopen_no_syn_data _ hnm_l last (by rw [hcs_nm]; simp) y m hcar
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.reopen_no_syn_data _ hnm_l inc hinc y m hcar
  have hlisten_clean' : ∀ n ∈ names (toHostLog (l ++ [ev])),
      Uniq.AllListenStartClean (cs' n) := by
    intro n hn inc hinc hx
    have hn_old := (hnames_eq n).mp hn
    by_cases heq : n = tcpNameId nm
    · subst heq
      simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
      rcases hinc with hp | rfl
      · exact hrows.listen_start_clean _ hn_old inc
          (by rw [hcs_nm]; exact List.mem_append_left _ hp) hx
      · have hstart : nextStart last'.toConn = nextStart last.toConn := by
          have hproto : last'.toConn.proto = last.toConn.proto := hproto_last'
          unfold nextStart
          rw [hproto]
        have hprefix := Uniq.startPrefix_proj_protoRel (a₁ := last'.agreed) (a₂ := last.agreed)
          (l₁ := last'.log) (l₂ := last.log) (Or.inl hproto_last')
        rw [hprefix]
        exact hrows.listen_start_clean _ hn_old last (by rw [hcs_nm]; simp) (hstart ▸ hx)
    · simp only [cs', heq, ↓reduceIte] at hinc
      exact hrows.listen_start_clean _ hn_old inc hinc hx
  have hrows' : RowsInv mem laws config key s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hreop_clean', hlisten_clean', ?_, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨n, hc, hle⟩ := hrows.count_ok; exact ⟨n, by rw [hcnt]; exact hc, hle⟩
    · intro i r0 g hs' hnm
      have hnm_l := (hnames_eq _).mp hnm
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_gen]; exact hrows.gen_mono nm.row row g hslot hnm_l
      · exact hrows.gen_mono i r0 g hs hnm_l
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_cold
      · exact hrows.cold_mask_sound i r0 hs
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_reset]; exact hrows.live_no_reset nm.row row hslot (hr_state ▸ hne)
      · exact hrows.live_no_reset i r0 hs hne
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_reports]; exact hrows.live_no_close_report nm.row row hslot (hr_state ▸ hne)
      · exact hrows.live_no_close_report i r0 hs hne
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_rxsh
      · exact hrows.rx_shift_eq i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_retrans]; exact hrows.retrans_limits_wf nm.row row hslot
      · exact hrows.retrans_limits_wf i r0 hs
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_state, hr_una, hr_iss]; exact hrows.syn_una_iss_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.syn_una_iss_sync i r0 hs hft
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_ends, hr_ts_offset]; exact hrows.ts_offset_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.ts_offset_sync i r0 hs hft
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_state, hr_agreed]; exact hrows.receive_shift_sync nm.row row hslot (hr_state ▸ hft)
      · exact hrows.receive_shift_sync i r0 hs hft
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_presync
      · exact hrows.pre_sync_clean i r0 hs
    · intro i r0 hs' hft
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_maxbuf hft
      · exact hrows.send_max_le_buf i r0 hs hft
    · intro nm' hnm' inc hinc hcr
      have hnm_l := (hnames_eq nm').mp hnm'
      by_cases heq : nm' = tcpNameId nm
      · subst heq
        simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
        rcases hinc with hp | rfl
        · exact hrows.all_syns_ws _ hnm_l inc (by rw [hcs_nm]; exact List.mem_append_left _ hp) hcr
        · rw [hproto_last'] at hcr ⊢
          exact hrows.all_syns_ws _ hnm_l last (by rw [hcs_nm]; simp) hcr
      · simp only [cs', heq, ↓reduceIte] at hinc
        exact hrows.all_syns_ws _ hnm_l inc hinc hcr
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15, w16⟩ := hr_slot_wf'
        have hgl_at : (cs' (slotRecordId nm.row row')).getLast? = some last' := by
          rw [hrec_id']
          simp [cs', last']
        refine ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14,
          fun hst => ⟨(w15 hst).1, last', hgl_at, by rw [hrec_id']; exact hr_match', (w15 hst).2⟩,
          fun hft => ?_⟩
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
          a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30⟩ := w16 hft
        exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
          a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29,
          last', hgl_at, by rw [hrec_id']; exact hr_match', a30⟩
      · have hwf := hrows.slot_wf i r0 hs
        have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwf.2.2.2.1, hwf.2.2.2.2.1, hwf.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.1, hwf.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_⟩
        · intro hst
          obtain ⟨hwk, inc, hgl, hm, hg⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          exact ⟨hwk, inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩
        · intro hft
          have hft_wf := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
          obtain ⟨inc, hgl, hm, hg⟩ := hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          exact ⟨hft_wf.1, hft_wf.2.1, hft_wf.2.2.1, hft_wf.2.2.2.1, hft_wf.2.2.2.2.1,
            hft_wf.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            hft_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            inc, by rw [hcs_eq]; exact hgl, hmatch_other i r0 inc hne hm, hg⟩
    · intro nm' hnm' inc hinc hno
      have hnm_l := (hnames_eq nm').mp hnm'
      have hinc_l : inc ∈ cs nm' := by
        by_cases heq : nm' = tcpNameId nm
        · subst heq
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · rw [hcs_nm]; exact List.mem_append_left _ hp
          · exfalso
            exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · simpa [cs', heq] using hinc
      have hno_l : ¬ ActiveRowOwns mem laws s l nm' inc := by
        rintro ⟨i, r0, hs, hne0, hnm0, hm0⟩
        by_cases hi : i = nm.row
        · subst hi
          obtain ⟨_, _, _, hr1⟩ := hs; obtain ⟨_, _, _, hr0⟩ := hslot
          rw [hr0] at hr1; obtain rfl := Option.some.inj (TcpLayerArrive.ok_inj hr1)
          rw [hrec_id] at hnm0; subst hnm0
          simp only [cs', ↓reduceIte, List.mem_append, List.mem_singleton] at hinc
          rcases hinc with hp | rfl
          · have hlk := (hreads.1 _ hnm_l).2.1
            rw [hcs_nm] at hlk
            have hend_t := linked_init_ended hlk inc hp
            rw [hm0.not_ended] at hend_t; cases hend_t
          · exact hno ⟨nm.row, row', hslot_at', by rw [hr_state]; exact hne_cl, hrec_id', hr_match'⟩
        · exact hno ⟨i, r0, (hslot_fwd i r0 hs).resolve_left (fun h => hi h.1) |>.2,
            hne0, hnm0, by rw [← hnm0]; exact hmatch_other i r0 inc hi (hnm0 ▸ hm0)⟩
      obtain ⟨hend, hunt, _⟩ := hrows.closed_inc_ended nm' hnm_l inc hinc_l hno_l
      exact ⟨hend, hunt, closed_inc_ended_timed_of_rowsInv hclock' hreads' hreop_clean' hlisten_clean' hnm' hinc hend⟩
    · intro i j r1 r2 hne hs1 hs2 hf1 hf2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hne
        · rw [hr_ends]; exact hrows.unique_tcb nm.row j row r2 hne hslot h2 (hr_state ▸ hf1) hf2
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [hr_ends]; exact hrows.unique_tcb i nm.row r1 row hne h1 hslot hf1 (hr_state ▸ hf2)
        · exact hrows.unique_tcb i j r1 r2 hne h1 h2 hf1 hf2
    · intro i j r1 r2 hne hs1 hs2 hl1 hl2
      rcases hslot_rel i r1 hs1 with ⟨rfl, rfl⟩ | ⟨_, h1⟩
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · exact absurd rfl hne
        · rw [hr_ends, hr_bound]; exact hrows.unique_listen nm.row j row r2 hne hslot h2 (hr_state ▸ hl1) hl2
      · rcases hslot_rel j r2 hs2 with ⟨rfl, rfl⟩ | ⟨_, h2⟩
        · rw [hr_ends, hr_bound]; exact hrows.unique_listen i nm.row r1 row hne h1 hslot hl1 (hr_state ▸ hl2)
        · exact hrows.unique_listen i j r1 r2 hne h1 h2 hl1 hl2
    · intro i r0 inc' hact hftw
      rcases hslot_rel i r0 hact.1 with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
      · have hftw0 : row.reopen.from_tw = true := by rw [← hr_reopen]; exact hftw
        have hact0 : ActiveRowInc mem laws s cs l nm.row row last :=
          ⟨hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
        have hst_sr := (hrows.reopen_saved_sync nm.row row last hact0 hftw0).1
        -- `row'` is open data (`IsOpenDataState`), never `.SynReceived`? Wait: handle both!
        have hinc_eq : inc' = last' := by
          have hgl := hact.2.2.1
          rw [hrec_id'] at hgl; simp [cs', last'] at hgl; exact hgl.symm
        subst hinc_eq
        obtain ⟨h1, h2, h3, pre, prev, hcs_eq, hp1, hp2, hp3, hrest⟩ :=
          hrows.reopen_saved_sync nm.row row last hact0 hftw0
        refine ⟨by rw [hr_state]; exact h1, by rw [hr_reopen]; exact h2, h3, pre, prev, ?_, hp1, hp2, hp3, ?_⟩
        · rw [hrec_id']; simp only [cs', ↓reduceIte]
          rw [hrec_id] at hcs_eq
          have hinit_eq : init = pre ++ [prev] := by
            have h1 : init ++ [last] = (pre ++ [prev]) ++ [last] := by
              simpa [List.append_assoc] using hcs_nm.symm.trans hcs_eq
            exact List.append_inj_left' h1 rfl
          rw [hinit_eq]; simp [List.append_assoc, last']
        · rw [hr_reopen, hr_ends, hr_rbuf_cap]
          rcases hrest with ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32,
            r33, r34, r35, r36, r37, r38, r39⟩
          refine ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
            r16, r17, r18, r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, r30, r31, r32,
            r33, r34, r35, r36, r37, ?_, ?_⟩
          · intro hon
            obtain ⟨ts0, ts1, ts2, ts3, ts4, ts5, ts6⟩ := r38 hon
            refine ⟨ts0, ts1, Nat.le_trans ts2 hnow_mono, ts3, ts4, ts5, fun tc htc => ?_⟩
            obtain ⟨u1, u2, u3, u4, u5, u6⟩ := ts6 tc htc
            exact ⟨u1, u2, u3, fun hf => Nat.lt_of_lt_of_le (u4 hf) (Nat.sub_le_sub_right hnow_mono _), u5, u6⟩
          · have remaining := r39
            iterate 48 (refine ⟨remaining.1, ?_⟩; replace remaining := remaining.2)
            refine ⟨?_, remaining.2⟩
            intro observed hobserved
            exact (remaining.1 observed (Nat.le_trans hnow_mono hobserved)).trans
              (remaining.1 row'.now.val hnow_mono).symm
      · have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
          simp [cs', hother_id_ne i r0 hne]
        have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by
          rw [← hcs_eq]; exact hact.2.2.1
        have hwf := hrows.slot_wf i r0 hs
        have hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
          cases hst : r0.state with
          | Closed => exact absurd hst hact.2.1
          | Listen =>
            obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
          | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
            have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
            obtain ⟨inc0, hgl0, hm0, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
            rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        rw [hcs_eq]
        exact hrows.reopen_saved_sync i r0 inc' ⟨hs, hact.2.1, hgl, hm⟩ hftw
  have hact_back : ∀ i r0 inc', ActiveRowInc mem laws s' cs' (l ++ [ev]) i r0 inc' →
      (i = nm.row ∧ r0 = row' ∧ inc' = last' ∧ ActiveRowInc mem laws s cs l nm.row row last) ∨
      (i ≠ nm.row ∧ ActiveRowInc mem laws s cs l i r0 inc') := by
    intro i r0 inc' ⟨hs', hne0, hgl', hm'⟩
    rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨hne, hs⟩
    · have hinc_eq : inc' = last' := by
        rw [hrec_id'] at hgl'; simp [cs', last'] at hgl'; exact hgl'.symm
      subst hinc_eq
      left
      refine ⟨rfl, rfl, rfl, hslot, hne_cl, by rw [hrec_id, hcs_nm]; simp, by rw [hrec_id]; exact hmatch0⟩
    · right
      have hcs_eq : cs' (slotRecordId i r0) = cs (slotRecordId i r0) := by
        simp [cs', hother_id_ne i r0 hne]
      have hgl : (cs (slotRecordId i r0)).getLast? = some inc' := by rw [← hcs_eq]; exact hgl'
      -- Recover `RowMatchesInc` at `l` from `hrows.slot_wf`
      have hwf := hrows.slot_wf i r0 hs
      have hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i r0) r0 inc' := by
        cases hst : r0.state with
        | Closed => exact absurd hst hne0
        | Listen =>
          obtain ⟨_, inc0, hgl0, hm0, _⟩ := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hst
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
        | SynSent | SynReceived | Established | FinWait1 | FinWait2 | CloseWait | Closing | LastAck | TimeWait =>
          have hft : HasFourTuple r0.state := by simp [HasFourTuple, hst]
          obtain ⟨inc0, hgl0, hm0, _⟩ := (hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          rw [hgl0] at hgl; obtain rfl := Option.some.inj hgl; exact hm0
      exact ⟨hne, hs, hne0, hgl, hm⟩
  have hnb' : NotBeforeInv mem laws s' cs' (l ++ [ev]) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.rto_floor nm.row row last hact0 (hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers, hr_rto]; exact hle⟩
      · exact hnb.rto_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · obtain ⟨t_arm, hta, hle⟩ := hnb.persist_floor nm.row row last hact0 (hr_timers ▸ hne_far)
        exact ⟨t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers]; exact hle⟩
      · exact hnb.persist_floor i r0 inc' hact0 hne_far
    · intro i r0 inc' hact hne_far
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hr_next, hr_una]
        exact hnb.persist_at_una nm.row row last hact0 (hr_timers ▸ hne_far)
      · exact hnb.persist_at_una i r0 inc' hact0 hne_far
    · intro i r0 inc' hact htw
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hr_timers, hr_reopen, hproto_last']; exact hnb.time_wait_exact nm.row row last hact0 (hr_state ▸ htw)
      · exact hnb.time_wait_exact i r0 inc' hact0 htw
    · intro i r0 hs' hne
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_timers, hr_reopen]; exact hnb.time_wait_only nm.row row hslot (hr_state ▸ hne)
      · exact hnb.time_wait_only i r0 hs hne
    · intro i r0 hs' hcl
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_ut_at] at hcl
        rw [hr_ut_ms, hr_state, hr_una, hr_max, hr_ka_ms, hr_probes]
        exact hnb.user_timeout_valid nm.row row hslot hcl
      · exact hnb.user_timeout_valid i r0 hs hcl
    · intro i r0 hs' hne_far
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · obtain ⟨hel, t_arm, hta, hlt⟩ := hnb.idle_positive_and_eligible nm.row row hslot (hr_timers ▸ hne_far)
        exact ⟨hr_idle_eq hel, t_arm, Nat.le_trans hta hnow_mono, by rw [hr_timers]; exact hlt⟩
      · exact hnb.idle_positive_and_eligible i r0 hs hne_far
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_idle_exact
      · exact hnb.idle_deadlines_exact i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_rtt_min
      · exact hnb.rtt_min_floor i r0 hs
    · intro i r0 hs'
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · rw [hr_timers]; exact hnb.timers_wake_eq nm.row row hslot
      · exact hnb.timers_wake_eq i r0 hs
  have hdue' : DueInv mem laws s' cs' (l ++ [ev]) := by
    have hsub : ∀ x ∈ l, x ∈ l ++ [ev] := fun x hx => List.mem_append_left _ hx
    have hr_rod : RowReadyOrDeferred row → RowReadyOrDeferred row' := by
      rintro (h1 | h2)
      · exact Or.inl (hr_owes h1)
      · exact Or.inr (by rw [hr_def]; exact h2)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i r0 inc' hact how
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at how; exact hr_rod (hdue.owed_conn_replies nm.row row last hact0 how)
      · exact hdue.owed_conn_replies i r0 inc' hact0 how
    · intro i r0 inc' hact hst hnx
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hss : row.send.next = row.send.iss := by
          rw [← hr_next, ← hr_iss]; exact hnx
        exact hr_rod (hdue.active_open_syn_due nm.row row last hact0 (hr_state ▸ hst) hss)
      · exact hdue.active_open_syn_due i r0 inc' hact0 hst hnx
    · intro i r0 inc' idx rx hact hidx hneeds hno
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at hidx hneeds hno
        obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed nm.row row last idx rx hact0 hidx hneeds hno
        refine ⟨by rw [hr_state]; exact a1, by rw [hr_state]; exact a2, by rw [hr_state]; exact a3, ?_⟩
        rcases hor with ⟨ha, ho⟩ | ⟨ha, hd, hdef⟩ | ⟨ht1, ht2⟩
        · exact Or.inl ⟨hr_ack ha, hr_owes ho⟩
        · exact Or.inr (Or.inl ⟨hr_ack ha, by rw [hr_def]; exact hd,
            hdef.imp (fun hd0 => by rw [hrec_id', ← hrec_id]; exact ackDeferredBelow_mono hsub hd0)
              (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr ⟨by rw [hr_timers]; exact ht1, by rw [hr_timers]; exact ht2⟩)
      · obtain ⟨a1, a2, a3, hor⟩ := hdue.ack_deadline_armed i r0 inc' idx rx hact0 hidx hneeds hno
        refine ⟨a1, a2, a3, ?_⟩
        rcases hor with a | ⟨b1, b2, hdef⟩ | c
        · exact Or.inl a
        · exact Or.inr (Or.inl ⟨b1, b2, hdef.imp (ackDeferredBelow_mono hsub) (fun hle => by rw [hclk, hnow1]; omega)⟩)
        · exact Or.inr (Or.inr c)
    · intro i r0 inc' t0 hact heo
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at heo
        obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed nm.row row last t0 hact0 heo
        refine ⟨by rw [hr_una, hr_max]; exact h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_timers]; exact b))
        · exact Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega))
      · obtain ⟨h1, hor⟩ := hdue.unacked_rto_armed i r0 inc' t0 hact0 heo
        refine ⟨h1, ?_⟩
        rcases hor with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · intro i r0 inc' b hact hpw hpos
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rw [hproto_last'] at hpw
        rcases hr_zwp hpos with hpos0 | how'
        · obtain ⟨ha, hb⟩ := hdue.zwp_armed nm.row row last b hact0 hpw hpos0
          refine ⟨fun heq => ?_, fun hlt => ?_⟩
          · rcases ha (by rw [← hr_una, ← hr_next]; exact heq) with x | y | z
            · exact Or.inl (hr_rod x)
            · exact Or.inr (Or.inl (by rw [hr_timers]; exact y))
            · exact Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega))
          · rcases hb (by rw [← hr_una, ← hr_next]; exact hlt) with x | y | z
            · exact Or.inl (hr_rod x)
            · exact Or.inr (Or.inl (by rw [hr_timers]; exact y))
            · exact Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega))
        · exact ⟨fun _ => Or.inl (Or.inl how'), fun _ => Or.inl (Or.inl how')⟩
      · obtain ⟨ha, hb⟩ := hdue.zwp_armed i r0 inc' b hact0 hpw hpos
        refine ⟨fun heq => ?_, fun hlt => ?_⟩
        · rcases ha heq with x | y | z
          · exact Or.inl x
          · exact Or.inr (Or.inl y)
          · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
        · rcases hb hlt with x | y | z
          · exact Or.inl x
          · exact Or.inr (Or.inl y)
          · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · intro i r0 inc' hact hfq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hdue.fin_queued_progress nm.row row last hact0 (hr_fin ▸ hfq) with a | b | c | d
        · exact Or.inl (hr_rod a)
        · exact Or.inr (Or.inl (by rw [hr_una, hr_max]; exact b))
        · exact Or.inr (Or.inr (Or.inl (by rw [hr_timers]; exact c)))
        · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega)))
      · rcases hdue.fin_queued_progress i r0 inc' hact0 hfq with a | b | c | d
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (Or.inl c))
        · exact Or.inr (Or.inr (Or.inr (by rw [hclk, hnow1]; omega)))
    · intro i r0 inc' hact hfq heq hempty
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · have hempty_old : row.send.buffer.len = 0#usize := by
          apply UScalar.eq_of_val_eq
          have hempty_val := congrArg UScalar.val hempty
          have hzero : (0#usize).val = 0 := by decide
          rw [hzero] at hempty_val ⊢
          omega
        exact hr_rod (hdue.fin_queued_ready nm.row row last hact0 (hr_fin ▸ hfq)
          (by rw [← hr_una, ← hr_max]; exact heq) hempty_old)
      · exact hdue.fin_queued_ready i r0 inc' hact0 hfq heq hempty
    · intro i r0 inc' hact hft hne hpos heq
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · rcases hr_zwp hpos with hpos0 | how'
        · rcases hdue.unsent_progress nm.row row last hact0 (hr_state ▸ hft) (hr_state ▸ hne) hpos0
              (by rw [← hr_una, ← hr_max]; exact heq) with a | b | c
          · exact Or.inl (hr_rod a)
          · exact Or.inr (Or.inl (by rw [hr_timers]; exact b))
          · exact Or.inr (Or.inr (by rw [hclk, hnow1, hr_rto]; omega))
        · exact Or.inl (Or.inl how')
      · rcases hdue.unsent_progress i r0 inc' hact0 hft hne hpos heq with a | b | c
        · exact Or.inl a
        · exact Or.inr (Or.inl b)
        · exact Or.inr (Or.inr (by rw [hclk, hnow1]; omega))
    · intro i r0 hs' hrst
      rcases hslot_rel i r0 hs' with ⟨rfl, rfl⟩ | ⟨_, hs⟩
      · exact hr_owes (hdue.pending_reset_tracked nm.row row hslot (hr_reset ▸ hrst))
      · exact hdue.pending_reset_tracked i r0 hs hrst
    · intro i r0 inc' hact hnp
      rcases hact_back i r0 inc' hact with ⟨rfl, rfl, rfl, hact0⟩ | ⟨_, hact0⟩
      · exfalso
        exact hnp (by
          show NoPendingEndpointObligations tcpEndpointConfig last.agreed
            (entries (last.carried ++ (last.own ++ [.entry e]))) last.start.isReopened
          rw [← List.append_assoc, entries_snoc_entry]
          exact noPending_snoc_dataUser he hmatch0.no_pending_obl)
      · rw [hrep]; exact hdue.pending_report_pullable i r0 inc' hact0 hnp
  have hontime' : OnTime r l [ev] t t :=
    onTime_snoc_dataUser_step he ht_e hmatch0.in_names hcs_nm hclock hreads hrows
      hmatch0.not_ended hclock' hqueue' hreads' hrows'
  exact ⟨hallowed, hclock', hqueue', hreads', hrows', hnb', hdue', hontime'⟩

#print axioms sentBefore_false_of_ge_max
#print axioms sndFlight_le_window_max_of_eventOk
#print axioms sndFlight_lt_half_of_eventOk
#print axioms outstanding_sndStep_sent
#print axioms dataUser_preserves_meta
#print axioms tcpTopRel_snoc_hostRefused
#print axioms live_dataUser_step_invs

#print axioms outstanding_una_true
#print axioms retrans_rto_snoc_dataUser
#print axioms urgentEndOffset_snoc_refused

end TcpLayerTopDataUserHelpers
