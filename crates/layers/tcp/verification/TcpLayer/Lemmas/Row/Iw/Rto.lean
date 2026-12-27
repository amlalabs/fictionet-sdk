import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickRtoShape
import TcpLayer.Lemmas.Timers.Tick.Rto.Shape.TickUnheldRetransmitShape

/-! # `IwCount` across a retransmission timeout (`TcpLayerTopRowIwRto`)

A timeout outside a zero-window probe sets the row's recovery to `Timeout`, so the lost-SYN
clause of `IwCount` (cwnd at most one SMSS outside a timeout's recovery) no longer holds of the
row. It need not: such a timeout of an established row with text outstanding and an open window
is recovery entered (`recoveryEntered`, RFC 5681 section 3.1 counts the initial window only until
loss recovery). The text at SND.UNA is outstanding on the log (`sent_before`), so the log holds a
stream send of it (`sentBefore_witness`). A zero-window probe timeout keeps recovery off the
timeout and cwnd as it was or at one SMSS (`CongestionBackoff`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowIwRto

/-- An octet held after a segment's data octets are entered was held before or is one of them. -/
theorem octetStep_fold_any (t : Tx) (inside : Bool) (O : List SentOctet) (y : UInt32)
    (h : ((List.range t.seg.data.length).foldl (TcpProtoSpec.SendStream.octetStep t inside) O).any
      (fun h => h.seq == y) = true) :
    O.any (fun h => h.seq == y) = true ∨
      ∃ i < t.seg.data.length, t.seg.firstDataSeq + UInt32.ofNat i = y := by
  rw [List.any_eq_true] at h
  obtain ⟨h', hm, hy⟩ := h
  have hy' : h'.seq = y := beq_iff_eq.mp hy
  rcases (TcpProtoSpec.SendStream.octetStep_fold t inside O t.seg.data.length).2 h' hm with
    ⟨h0, h0m, hseq, _⟩ | ⟨i, hi, hseq, _⟩
  · exact Or.inl (List.any_eq_true.mpr ⟨h0, h0m, beq_iff_eq.mpr (hseq.symm.trans hy')⟩)
  · exact Or.inr ⟨i, hi, hseq.symm.trans hy'⟩

/-- A position outstanding on the log (`sentBefore`) is a data octet of a stream send in the
log, entered with its value (`ShapeOk`). -/
theorem sentBefore_witness (a : Agreed) (y : UInt32) (tr : List (Entry Msg))
    (shape : ShapeOk tr) (h : sentBefore a (proj tr) y = true) :
    ∃ pe ∈ prefixes tr, ∃ x m, pe.2 = Entry.sent x m ∧ streamSend a (proj pe.1) x.seg = true ∧
      ∃ i < x.seg.data.length, x.seg.firstDataSeq + UInt32.ofNat i = y := by
  induction tr using List.reverseRecOn with
  | nil =>
    exfalso
    unfold sentBefore sentOctets at h
    simp [proj, withPrefix, withPrefixAux] at h
  | append_singleton tr e ih =>
    have shape0 : ShapeOk tr := fun x hx => shape x (List.mem_append_left _ hx)
    have lift : ∀ {P : List (Entry Msg) × Entry Msg → Prop}, (∃ pe ∈ prefixes tr, P pe) →
        ∃ pe ∈ prefixes (tr ++ [e]), P pe := by
      intro P ⟨pe, hm, hp⟩
      refine ⟨pe, ?_, hp⟩
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc]
      exact List.mem_append_left _ hm
    have hproj : proj (tr ++ [e]) = proj tr ++ (e.event?).toList := by
      unfold proj; rw [List.filterMap_append]; cases hh : e.event? <;> simp [List.filterMap, hh]
    cases hev : e.event? with
    | none =>
      rw [hproj, hev] at h; simp only [Option.toList_none, List.append_nil] at h
      exact lift (ih shape0 h)
    | some ev =>
      rw [hproj, hev] at h; simp only [Option.toList_some] at h
      cases ev with
      | sent t =>
        have he : ∃ m, e = Entry.sent t m := by
          cases e with
          | wire w =>
            exfalso
            simp only [Entry.event?, Option.some.injEq] at hev
            subst hev
            exact shape _ (List.mem_append_right _ (List.mem_singleton_self _))
          | sent x m =>
            simp only [Entry.event?, Option.some.injEq, Event.sent.injEq] at hev
            exact ⟨m, by rw [hev]⟩
          | user t' c => cases c <;> simp [Entry.event?] at hev
          | _ => simp [Entry.event?] at hev
        obtain ⟨m, rfl⟩ := he
        unfold sentBefore at h
        rw [TcpProtoSpec.SendStream.sentOctets_sent] at h
        by_cases hk : (t.seg.header.flags.rst || keepAliveForm (sndState a (proj tr)) t.seg) = true
        · simp only [hk, ↓reduceIte] at h; exact lift (ih shape0 h)
        · have hk' : (t.seg.header.flags.rst || keepAliveForm (sndState a (proj tr)) t.seg) = false := by
            simpa using hk
          simp only [hk', Bool.false_eq_true, ↓reduceIte] at h
          rcases octetStep_fold_any t _ _ y h with h0 | ⟨i, hi, hy⟩
          · exact lift (ih shape0 h0)
          · refine ⟨(tr, Entry.sent t m), ?_, t, m, rfl, ?_, i, hi, hy⟩
            · rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc]
              exact List.mem_append_right _ (List.mem_singleton_self _)
            · unfold streamSend
              simp only [Bool.not_eq_true, Bool.or_eq_true, not_or] at hk
              simp [hk.1, hk.2]
      | received r =>
        unfold sentBefore at h
        rw [TcpProtoSpec.SendStream.sentOctets_received] at h
        split at h
        · rw [List.any_eq_true] at h
          obtain ⟨h', hm, hy⟩ := h
          exact lift (ih shape0 (List.any_eq_true.mpr ⟨h', (List.mem_filter.mp hm).1, hy⟩))
        · exact lift (ih shape0 h)
      | _ =>
        unfold sentBefore at h
        rw [TcpProtoSpec.SendStream.sentOctets_other _ _ _ rfl rfl] at h
        exact lift (ih shape0 h)

/-- A position outstanding on the log is outstanding payload (`dataOutstanding`). -/
theorem dataOutstanding_of_sentBefore (a : Agreed) (y : UInt32) (tr : List (Entry Msg))
    (shape : ShapeOk tr) (h : sentBefore a (proj tr) y = true)
    (out : outstanding (sndState a (proj tr)) y = true) : dataOutstanding a tr = true := by
  obtain ⟨pe, hm, x, m, he, hs, i, hi, hy⟩ := sentBefore_witness a y tr shape h
  unfold dataOutstanding
  rw [List.any_eq_true]
  refine ⟨pe, hm, ?_⟩
  rw [he]
  simp only [hs, Bool.true_and]
  rw [List.any_eq_true]
  exact ⟨i, List.mem_range.mpr hi, by rw [hy]; exact out⟩

/-- SND.UNA is outstanding when SND.MAX is past it. -/
theorem outstanding_una (st : SndState) (u m : Nat) (hiss : st.iss.isSome = true)
    (huna : st.una = UInt32.ofNat u) (hnxt : st.nxt = UInt32.ofNat m)
    (hlt : u < m) (hdiff : m - u ≤ 1073741826) :
    outstanding st (UInt32.ofNat u) = true := by
  have hsub : (UInt32.ofNat m - UInt32.ofNat u).toNat = m - u := by
    have h1 : UInt32.ofNat m - UInt32.ofNat u = UInt32.ofNat (m - u) := by
      apply UInt32.toNat_inj.mp
      rw [UInt32.toNat_sub, UInt32.toNat_ofNat', UInt32.toNat_ofNat', UInt32.toNat_ofNat']
      have hsz : UInt32.size = 4294967296 := rfl
      omega
    rw [h1, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  unfold outstanding
  rw [← TcpProtoSpec.SerialEquivalence.inRange32_eq]
  unfold TcpProtoSpec.Before.inRange32
  rw [hiss, huna, hnxt, hsub]
  simp
  omega

/-- **`IwCount` after a retransmission timeout with data outstanding.** -/
theorem iwCount_of_rto {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat}
    {row row' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {t : Nat} {es : List (Entry Msg)}
    (h : TcpLayerTopRowIwCount.IwCount row inc)
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc)
    (shape : ShapeOk (entries inc.log))
    (maxLe : HasFourTuple row.state → row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (flight : row.send.una.val < row.send.max.val)
    (span : row.send.max.val - row.send.una.val ≤ 1073741826)
    (cong : TcpLayerTopTimersTickRtoShape.CongestionBackoff row row'.congestion)
    (four : HasFourTuple row'.state → HasFourTuple row.state)
    (state : row'.state = row.state)
    (iss : row'.send.iss = row.send.iss) (una : row'.send.una = row.send.una)
    (smax : row'.send.max = row.send.max) (fin : row'.send.fin = row.send.fin)
    (len : row'.send_buffer.len = row.send_buffer.len)
    (bit : (row'.cold_mask.val &&& conn.COLD_IW.val) = (row.cold_mask.val &&& conn.COLD_IW.val))
    (iw : row.send_cold.iw_sent.val ≤ row'.send_cold.iw_sent.val)
    (agreed : inc'.agreed = inc.agreed)
    (log : entries inc'.log = entries inc.log ++ .timerExpired t :: es)
    (quiet : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e) :
    TcpLayerTopRowIwCount.IwCount row' inc' := by
  have silent : ∀ e ∈ Entry.timerExpired t :: es, TcpLayerTopRowRecovery.Silent e := by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl rfl
    · exact (quiet e he).silent
  have keep := TcpLayerTopRowRecovery.iwLogKept_append_silent agreed log silent
  intro f tw e d r q
  have f0 := four f
  have tw0 : row.state ≠ .TimeWait := by rw [← state]; exact tw
  obtain ⟨e0, d0, r0, c0, s0⟩ := keep e d r
  have q0 : row.send.fin = .None ∨ row.send.max.val < textStart row + row.send_buffer.len.val := by
    unfold textStart at q ⊢; rw [fin, smax, una, iss, len] at q; exact q
  obtain ⟨m1, u1, i1, l1⟩ := h f0 tw0 e0 d0 r0 q0
  refine ⟨by rw [bit]; exact m1, by rw [una, iss]; exact u1, by omega, fun hs => ?_⟩
  obtain ⟨cw1, nt1⟩ := l1 (s0 hs)
  obtain ⟨cmss, _, _, crec, _, cprobe, cnot⟩ := cong
  -- the row's SYN is acknowledged on an established log
  have hsentIss : row.send.iss.val < row.send.max.val := by omega
  obtain ⟨hstIss, hstUna, hstNxt, hstSyn, _, hstWnd, _⟩ := matched.snd_sync f0 hsentIss
  have hsynAcked : (sndState inc.agreed inc.proto).synAcked = true := by
    change established inc.agreed inc.proto = true at e0
    unfold established at e0
    simp only [Bool.and_eq_true] at e0
    exact e0.2
  have hissLt : row.send.iss.val < row.send.una.val := by
    rw [hstSyn] at hsynAcked; exact of_decide_eq_true hsynAcked
  by_cases zwp : (!(decide (row.send.una = row.send.iss)) && (row.send.window == 0#u64)) = true
  · -- a zero-window probe timeout: recovery off the timeout, cwnd kept or one SMSS
    refine ⟨?_, ?_⟩
    · rw [cmss]
      cases hp : TcpLayerTopTimersTickRtoShape.rtoProbe row
      · rw [(cnot hp).1]
      · rw [(cprobe hp).1]; exact cw1
    · rw [crec]; simp only [zwp, ↓reduceIte]; exact fun h => nomatch h
  · -- an open window: the timeout enters recovery, or no text is queued past SND.MAX
    exfalso
    have hwin : row.send.window ≠ 0#u64 := by
      intro hz
      apply zwp
      have hne : row.send.una ≠ row.send.iss := fun he => by
        rw [he] at hissLt; exact Nat.lt_irrefl _ hissLt
      simp [hne, hz]
    have hts : textStart row = row.send.una.val := by unfold textStart; omega
    have hbuf : row.send.una.val < textStart row + row.send_buffer.len.val := by
      rcases q0 with hf | hm
      · have := maxLe f0; rw [hf] at this; simp only [Nat.add_zero] at this; omega
      · omega
    have hsb : sentBefore inc.agreed inc.proto (UInt32.ofNat row.send.una.val) = true := by
      rw [matched.sent_before f0 row.send.una.val (by omega) (by
        rw [Nat.lt_min]; exact ⟨hbuf, by omega⟩)]
      exact decide_eq_true flight
    have hissSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hstIss]; rfl
    have hout := outstanding_una _ _ _ hissSome hstUna hstNxt flight span
    have hdata := dataOutstanding_of_sentBefore inc.agreed _ (entries inc.log) shape hsb hout
    have hwSome := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed inc.proto
      hsynAcked
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hwSome
    obtain ⟨_, _, heff⟩ := hstWnd tw0 w.1 w.2.1 w.2.2 hw
    have hpos : 0 < ((effectiveWindow inc.agreed inc.proto).map (·.2)).getD 0 := by
      unfold effectiveWindow
      dsimp only
      rw [hw]
      simp only [Option.map_some, Option.getD_some]
      rw [heff]
      exact Nat.pos_of_ne_zero (fun z => hwin (UScalar.eq_of_val_eq (by rw [z]; rfl)))
    have hent : recoveryEntered inc'.agreed (entries inc'.log) = true := by
      rw [agreed, log, show entries inc.log ++ Entry.timerExpired t :: es =
        (entries inc.log ++ [Entry.timerExpired t]) ++ es by simp]
      apply recoveryEntered_append
      unfold recoveryEntered
      rw [TcpLayerTopHandshakeUserTrace.prefixes_snoc, List.any_append, Bool.or_eq_true]
      right
      simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true]
      right
      exact ⟨⟨e0, hdata⟩, decide_eq_true hpos⟩
    rw [hent] at r
    exact absurd r (by simp)

#print axioms iwCount_of_rto

end TcpLayerTopRowIwRto
