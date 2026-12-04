import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc
/-! # The send side of an open row after an ACK (`TcpLayerTopDataGeneralGoAckSnd`)

The clauses of `RowMatchesInc` that read the send sequence space, for a row
`c'` that an ACK left from `c` (`arrive_ack_with` answered `Go`, and the
later steps of `arrive_open_general_with` left the send fields alone), and
the record's new last log `procInc inc (.received x m :: es)` (`es` the
reaction, `ReactEntry`). Each lemma takes, as hypotheses, the facts of the
Rust run it reads (the shape `TcpLayerTopCloseArriveAckSyncSpec` and
`TcpLayerTopDataCong` give them); the ACK is `A = lifted U aw`, the lift of
SEG.ACK against SND.UNA `U` (`seq::lift_seq`), in `[U - MAX.SND.WND, SND.MAX]`.

* `unsent_syn_no_syns_go`, `fin_sent_iff_go`, `fin_in_closing_go`,
  `sent_le_now_go`, `rx_ack_window_go`: our SYNs, our FIN, the octets sent
  and the last ACK's window.
* `snd_sync_go`: SND.UNA, SND.NXT, ISS, SND.WND and its WL1/WL2, MAX.SND.WND
  (RFC 9293 §3.10.7.4 fifth check), on a row whose SYN is acknowledged or
  whose SND.UNA the ACK leaves where it was.
* `written_eq_go`, `send_buf_bytes_go`: the octets the application wrote,
  and the send buffer as the part of them not yet acknowledged.
-/

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckSeq TcpLayerTopDataGeneralGoAckObs
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckSnd

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}

/-- The states in which our FIN has been queued or sent (`fin_in_closing`). -/
def FinState (s : conn.State) : Prop :=
  s = .FinWait1 ∨ s = .FinWait2 ∨ s = .Closing ∨ s = .LastAck ∨ s = .TimeWait

theorem unsent_syn_no_syns_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hiss : c'.send.iss = c.send.iss) (hmax : c'.send.max = c.send.max) :
    HasFourTuple c'.state → c'.send.max.val = c'.send.iss.val →
      ourSyns (procInc inc (.received x m :: es)).proto = [] := by
  intro _ h
  rw [proto_procInc, (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.1]
  exact (hm.unsent_syn_no_syns hft (by rw [← hmax, ← hiss]; exact h)).1

theorem fin_sent_iff_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hes : ∀ e ∈ es, ReactEntry e) (hfin : c'.send.fin = c.send.fin) :
    HasFourTuple c'.state →
      (∀ at' : U64, c'.send.fin = conn.Fin.Sent at' →
        ourFinSeq (procInc inc (.received x m :: es)).proto = some (UInt32.ofNat at'.val)) ∧
      ((c'.send.fin = conn.Fin.None ∨ c'.send.fin = conn.Fin.Queued) →
        ourFinSeq (procInc inc (.received x m :: es)).proto = none) := by
  intro _
  rw [proto_procInc, (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.2.1, hfin]
  exact hm.fin_sent_iff hft

theorem fin_in_closing_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hclos : FinState c'.state → FinState c.state) (hfin : c'.send.fin = c.send.fin) :
    FinState c'.state → c'.send.fin ≠ conn.Fin.None := by
  intro h
  rw [hfin]
  exact hm.fin_in_closing (hclos h)

theorem sent_le_now_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hes : ∀ e ∈ es, ReactEntry e) (hnow : c'.now = c.now) :
    ∀ t, c'.now.val ≤ t →
      bytesSent (procInc inc (.received x m :: es)).proto t =
        bytesSent (procInc inc (.received x m :: es)).proto c'.now.val := by
  intro t ht
  have hb := (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.2.2.1
  rw [proto_procInc, hb, hb, hnow]
  rw [hnow] at ht
  exact hm.sent_le_now t ht

theorem rx_ack_window_go {c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {w : U16}
    (hes : ∀ e ∈ es, ReactEntry e)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hhas : c'.has_rx_ack_window = true) (hlast : c'.last_rx_ack_window = w)
    (hwx : x.seg.header.window = UInt16.ofNat w.val) :
    HasFourTuple c'.state →
      (if c'.has_rx_ack_window then some (UInt16.ofNat c'.last_rx_ack_window.val) else none) =
        ((rxs (procInc inc (.received x m :: es)).proto).filter
          (fun r => r.d.action == .process && r.seg.header.flags.ack)).getLast?.map
          (·.seg.header.window) := by
  intro _
  rw [proto_procInc, (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).2.2.2.2,
    List.filter_append]
  have hx : [x].filter (fun r => r.d.action == .process && r.seg.header.flags.ack) = [x] := by
    simp [hact, hackf]
  rw [hx, List.getLast?_concat, hhas, hlast]
  simp [hwx]

/-- A processed in-range ACK advances the log's sender state exactly when
its lifted sequence number advances the native SND.UNA. This also covers
the ACK of our SYN and arrivals carrying FIN. -/
theorem snd_after_lifted_ack {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {aw : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (four : HasFourTuple c.state)
    (synSent : c.send.iss.val < c.send.max.val)
    (cycle : 4294967296 ≤ c.send.una.val) (ordered : c.send.una.val ≤ c.send.max.val)
    (flight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (maxWindow : c.send.max_window.val ≤ 1073725440)
    (processed : x.d.action = .process) (ackFlag : x.seg.header.flags.ack = true)
    (wire : x.seg.header.ack = UInt32.ofNat aw) (wireBound : aw < 4294967296)
    (low : c.send.una.val - c.send.max_window.val ≤ lifted c.send.una.val aw)
    (high : lifted c.send.una.val aw ≤ c.send.max.val) :
    let ack := lifted c.send.una.val aw
    let after := sndState inc.agreed (inc.proto ++ [.received x])
    acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack) ∧
    after.iss = some (UInt32.ofNat c.send.iss.val) ∧
    after.nxt = UInt32.ofNat c.send.max.val ∧
    after.una = UInt32.ofNat (if c.send.una.val < ack then ack else c.send.una.val) := by
  obtain ⟨iss, una, nxt⟩ := snd_una_nxt hm four synSent
  obtain ⟨liftWire, advance, _, inRange, _⟩ := lifted_ack_cmp
    c.send.una.val c.send.max.val c.send.max_window.val aw cycle ordered
    (by omega) maxWindow wireBound low high
  have hasIss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [iss]; rfl
  have advancing :
      (lt32 (sndState inc.agreed inc.proto).una x.seg.header.ack &&
        le32 x.seg.header.ack (sndState inc.agreed inc.proto).nxt) =
      decide (c.send.una.val < lifted c.send.una.val aw) := by
    rw [wire, una, nxt, advance, inRange, Bool.and_true]
  dsimp only
  refine ⟨(TcpLayerTopCloseArriveOpenFinRfc.acksNew_iff_process_ack _ _ _ processed ackFlag hasIss).trans
    advancing, ?_⟩
  rw [TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack _ _ _ processed ackFlag hasIss]
  dsimp only
  refine ⟨iss, nxt, ?_⟩
  rw [advancing, wire, ← liftWire, una]
  by_cases advances : c.send.una.val < lifted c.send.una.val aw
  · simp only [advances, decide_true, ↓reduceIte]
  · simp only [advances, decide_false, Bool.false_eq_true, ↓reduceIte]

/-- An arrival and its reaction keep a send window that is set: the log's
`sndStep` only ever replaces `wnd` by `some`. This is why the `wnd = none`
conjunct of `snd_sync` holds vacuously after every ACK step whose log had a
window before (`wnd_none_clause`). -/
theorem wnd_isSome_procInc {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ReactEntry e) (h : (sndState inc.agreed inc.proto).wnd.isSome = true) :
    (sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto).wnd.isSome = true := by
  have hst' : sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto =
      sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    rw [proto_procInc]
    exact (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).1
  rw [hst']
  exact TcpProtoSpec.SendStream.sndStep_wnd_isSome _ _ _ h

/-- `snd_sync`'s `wnd = none` conjunct, for a log whose send window is set. -/
theorem wnd_none_clause {st : SndState} {P : Prop} {wl1 irs wl2 iss : U64} {ps : Option Rx}
    (h : st.wnd.isSome = true) : P → WndUnsetSync wl1 irs wl2 iss ps st.wnd :=
  fun _ _ _ hw => by rw [hw] at h; cases h

/-- SND.UNA, SND.NXT, ISS, SND.WND with SND.WL1 and SND.WL2, and MAX.SND.WND
after an ACK on a row whose SYN is acknowledged (`iss < una`) or whose
SND.UNA the ACK does not move (`hsa`), in a state other than TIME-WAIT. `aw` is SEG.ACK, `A = lifted U aw` its lift against
SND.UNA `U`; `wv` is SEG.WND as received. The Rust facts: SND.UNA moves to
`A` when `U < A`; SND.WND, SND.WL1, SND.WL2 take SEG.WND (scaled), SEG.SEQ
and `A` when `U ≤ A` and the segment is newer than the last update
(`update_window_scaled`); otherwise SND.WL1 and SND.WL2 stay and the width
loses the octets acknowledged, saturating at 0 (`take_window`), which is
`SndState.effWnd`'s step; MAX.SND.WND takes the larger of itself and the
scaled SEG.WND. -/
theorem snd_sync_go {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {x : Rx} {m : RecvMore} {es : List (Entry Msg)} {aw wv : Nat}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (htw : c.state ≠ .TimeWait)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hsyn : c.send.iss.val < c.send.max.val)
    (hsa : c.send.iss.val < c.send.una.val ∨ ¬ c.send.una.val < lifted c.send.una.val aw)
    (hcyc : 4294967296 ≤ c.send.una.val) (hle : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hmw : c.send.max_window.val ≤ 1073725440)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hps : (peerSyn inc.proto).isSome = true)
    (hact : x.d.action = .process) (hackf : x.seg.header.flags.ack = true)
    (hsynx : x.seg.header.flags.syn = false)
    (hackw : x.seg.header.ack = UInt32.ofNat aw) (haw : aw < 4294967296)
    (hwin : x.seg.header.window.toNat = wv)
    (hlo : c.send.una.val - c.send.max_window.val ≤ lifted c.send.una.val aw)
    (hhi : lifted c.send.una.val aw ≤ c.send.max.val)
    (hiss' : c'.send.iss = c.send.iss) (hmax' : c'.send.max = c.send.max)
    (huna' : c'.send.una.val =
      if c.send.una.val < lifted c.send.una.val aw then lifted c.send.una.val aw else c.send.una.val)
    (hmw' : c'.send.max_window.val = max c.send.max_window.val (wv * 2 ^ c.agreed.send_shift.val))
    (hupd : c.send.una.val ≤ lifted c.send.una.val aw →
      (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
        (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
          le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true →
      c'.send.window.val = wv * 2 ^ c.agreed.send_shift.val ∧
      UInt32.ofNat c'.send.wl1.val = x.seg.header.seq ∧
      c'.send.wl2.val = lifted c.send.una.val aw)
    (hkeep : ¬ (c.send.una.val ≤ lifted c.send.una.val aw ∧
      (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
        (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
          le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true) →
      c'.send.window.val = c.send.window.val - (lifted c.send.una.val aw - c.send.una.val) ∧
        c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) :
    let st := sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto
    st.iss = some (UInt32.ofNat c'.send.iss.val) ∧
    st.una = UInt32.ofNat c'.send.una.val ∧
    st.nxt = UInt32.ofNat c'.send.max.val ∧
    st.synAcked = decide (c'.send.iss.val < c'.send.una.val) ∧
    st.maxWnd = c'.send.max_window.val ∧
    (∀ wl1 wl2 wnd, st.wnd = some (wl1, wl2, wnd) →
      wl1 = UInt32.ofNat c'.send.wl1.val ∧
      wl2 = UInt32.ofNat c'.send.wl2.val ∧
      st.effWnd = c'.send.window.val) ∧
    (∀ ps, peerSyn inc.proto = some ps → st.wnd = none →
      c'.send.wl1 = c.recv.irs ∧
      UInt32.ofNat c'.send.wl2.val = initialWl2 ps (UInt32.ofNat c'.send.iss.val) ∧
      ps.seg.header.seq = UInt32.ofNat c.recv.irs.val) := by
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_sa, hs_mw, hs_wnd, hs_last⟩ := hm.snd_sync hft hsyn
  set U := c.send.una.val with hU
  set N := c.send.max.val with hN
  set A := lifted U aw with hA
  obtain ⟨hofA, hlt, hle32, hnxt32, -⟩ :=
    lifted_ack_cmp U N c.send.max_window.val aw hcyc hle (by omega) hmw haw hlo hhi
  have hst' : sndState (procInc inc (.received x m :: es)).agreed
      (procInc inc (.received x m :: es)).proto =
      sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    rw [proto_procInc]
    exact (observers_after inc.agreed inc.proto x _ (cwndOnly_proj hes)).1
  rw [hst']
  have hpw : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) = wv * 2 ^ c.agreed.send_shift.val := by
    unfold peerWindow
    have : x.seg.isSyn = false := by unfold Segment.isSyn; simp [hsynx]
    rw [this, hshift, hwin]; rfl
  have hisSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hs_iss]; rfl
  by_cases hwn : (sndState inc.agreed inc.proto).wnd = none
  · -- No window yet (a passive open with our SYN unacknowledged): the update test reads
    -- SND.WL1 = IRS and SND.WL2 = ISS (the peer's SYN and ours), which the row holds
    -- (`snd_sync`'s last conjunct); the ACK does not move SND.UNA.
    have hsaF : (sndState inc.agreed inc.proto).synAcked = false :=
      TcpProtoSpec.SendStream.synAcked_false_of_wnd_none _ _ hwn
    have hnadv : ¬ U < A := by
      rcases hsa with h | h
      · exfalso
        rw [hs_sa] at hsaF
        exact (of_decide_eq_false hsaF) h
      · exact h
    obtain ⟨ps, hpsEq⟩ := Option.isSome_iff_exists.mp hps
    obtain ⟨hwl1, hwl2, hl⟩ := hs_last htw ps hpsEq hwn
    have hdF : decide (U < A) = false := decide_eq_false hnadv
    have hfresh0 : (lt32 ps.seg.header.seq x.seg.header.seq ||
        (ps.seg.header.seq == x.seg.header.seq &&
          le32 (initialWl2 ps (UInt32.ofNat c.send.iss.val)) (UInt32.ofNat aw))) =
        (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
          (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
            le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) := by
      rw [hl, hwl1, ← hwl2, hackw]
    unfold sndStep
    simp only [hact, hackf, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw]
    rw [hs_una, hs_nxt, hackw, hlt, hnxt32, hwn, hpsEq, hs_iss, hdF]
    simp only [initialNewer, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte]
    rw [hfresh0]
    refine ⟨by rw [hiss'], ?_, by rw [hmax'], ?_, ?_, ?_, ?_⟩
    · rw [huna']
      simp only [hnadv, ↓reduceIte]
    · rw [hs_sa, huna', hiss']
      simp only [hnadv, ↓reduceIte]
    · show max (sndState inc.agreed inc.proto).maxWnd (wv * 2 ^ c.agreed.send_shift.val) =
        c'.send.max_window.val
      rw [hs_mw, hmw']
    · intro wl1 wl2 wnd hwnd
      by_cases hc : (decide (U ≤ A) && (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
          (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
            le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack))) = true
      · rw [hle32, hc] at hwnd
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwnd
        obtain ⟨rfl, rfl, rfl⟩ := hwnd
        rw [hle32, hc]
        simp only [↓reduceIte]
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hw', hl1', hl2'⟩ := hupd hc.1 hc.2
        refine ⟨hl1'.symm, ?_, hw'.symm⟩
        rw [hl2', hofA]
      · rw [hle32, Bool.eq_false_iff.mpr hc] at hwnd
        simp at hwnd
    · intro ps' hps' hw
      by_cases hc : (decide (U ≤ A) && (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
          (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
            le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack))) = true
      · rw [hle32, hc] at hw
        simp at hw
      · have hnot : ¬ (U ≤ A ∧ (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
            (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true) := by
          intro hh
          apply hc
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact hh
        obtain ⟨-, hk1, hk2⟩ := hkeep hnot
        obtain rfl := Option.some.inj hps'
        exact ⟨hk1.trans hwl1, by rw [hk2, hiss']; exact hwl2, hl⟩
  obtain ⟨wl1₀, wl2₀, wnd₀, hw0⟩ : ∃ a b d, (sndState inc.agreed inc.proto).wnd = some (a, b, d) := by
    cases h : (sndState inc.agreed inc.proto).wnd with
    | none => exact absurd h hwn
    | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
  obtain ⟨hw1, hw2, hw3⟩ := hs_wnd htw wl1₀ wl2₀ wnd₀ hw0
  have hfresh : (lt32 wl1₀ x.seg.header.seq || (wl1₀ == x.seg.header.seq && le32 wl2₀ (UInt32.ofNat aw))) =
      (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
        (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
          le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) := by
    rw [hw1, hw2, hackw]
  unfold sndStep
  simp only [hact, hackf, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw]
  rcases hsa with hsa | hnadv
  · have hsa_true : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [hs_sa]; exact decide_eq_true hsa
    rw [hs_una, hs_nxt, hackw, hlt, hnxt32, hsa_true, hw0]
    simp only [Bool.and_true, Bool.not_true, Bool.false_and, Bool.false_or, Bool.true_or]
    rw [hfresh]
    refine ⟨by rw [hs_iss, hiss'], ?_, by rw [hmax'], ?_, ?_, ?_,
      fun _ _ hw => by split at hw <;> simp at hw⟩
    · by_cases h : U < A
      · rw [decide_eq_true h, huna']
        simp only [h, ↓reduceIte]
        exact hofA.symm
      · rw [decide_eq_false h, huna']
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · rw [huna', hiss']
      have : c.send.iss.val < (if U < A then A else U) := by split <;> omega
      simp only [this, decide_true]
    · show max (sndState inc.agreed inc.proto).maxWnd (wv * 2 ^ c.agreed.send_shift.val) =
        c'.send.max_window.val
      rw [hs_mw, hmw']
    · intro wl1 wl2 wnd hwnd
      by_cases hc : (decide (U ≤ A) && (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
          (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
            le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack))) = true
      · rw [hle32, hc] at hwnd
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwnd
        obtain ⟨rfl, rfl, rfl⟩ := hwnd
        rw [hle32, hc]
        simp only [↓reduceIte]
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hw', hl1', hl2'⟩ := hupd hc.1 hc.2
        refine ⟨hl1'.symm, ?_, hw'.symm⟩
        rw [hl2', hofA]
      · rw [hle32, Bool.eq_false_iff.mpr hc] at hwnd
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwnd
        rw [hle32, Bool.eq_false_iff.mpr hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rfl, rfl, rfl⟩ := hwnd
        have hnot : ¬ (U ≤ A ∧ (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
            (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true) := by
          intro hh
          apply hc
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact hh
        obtain ⟨hk3, hk1, hk2⟩ := hkeep hnot
        rw [hk1, hk2, hk3]
        refine ⟨hw1, hw2, ?_⟩
        -- The width loses the octets acknowledged: `A - U` on the lifted
        -- line, `SEG.ACK - SND.UNA` in sequence space when SND.UNA moves.
        by_cases hadv : U < A
        · have hsub : (UInt32.ofNat aw - UInt32.ofNat U).toNat = A - U := by
            rw [← hofA]
            simp only [UInt32.toNat_sub, UInt32.toNat_ofNat']
            have h2 : (2 : Nat) ^ 32 = 4294967296 := by decide
            rw [h2]
            omega
          rw [decide_eq_true hadv]
          simp only [↓reduceIte]
          rw [hsub, hw3]
        · rw [decide_eq_false hadv]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hw3]
          omega
  · -- SND.UNA does not move (the ACK is not above it): the latch of our SYN
    -- stays, the window update test is the same, and the width loses nothing.
    have hdF : decide (U < A) = false := decide_eq_false hnadv
    rw [hs_una, hs_nxt, hackw, hlt, hnxt32, hw0, hdF]
    simp only [Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte]
    rw [hfresh]
    refine ⟨by rw [hs_iss, hiss'], ?_, by rw [hmax'], ?_, ?_, ?_,
      fun _ _ hw => by split at hw <;> simp at hw⟩
    · rw [huna']
      simp only [hnadv, ↓reduceIte]
    · rw [hs_sa, huna', hiss']
      simp only [hnadv, ↓reduceIte]
    · show max (sndState inc.agreed inc.proto).maxWnd (wv * 2 ^ c.agreed.send_shift.val) =
        c'.send.max_window.val
      rw [hs_mw, hmw']
    · intro wl1 wl2 wnd hwnd
      by_cases hc : (decide (U ≤ A) && (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
          (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
            le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack))) = true
      · rw [hle32, hc] at hwnd
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwnd
        obtain ⟨rfl, rfl, rfl⟩ := hwnd
        rw [hle32, hc]
        simp only [↓reduceIte]
        rw [Bool.and_eq_true, decide_eq_true_eq] at hc
        obtain ⟨hw', hl1', hl2'⟩ := hupd hc.1 hc.2
        refine ⟨hl1'.symm, ?_, hw'.symm⟩
        rw [hl2', hofA]
      · rw [hle32, Bool.eq_false_iff.mpr hc] at hwnd
        simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hwnd
        rw [hle32, Bool.eq_false_iff.mpr hc]
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨rfl, rfl, rfl⟩ := hwnd
        have hnot : ¬ (U ≤ A ∧ (lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
            (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
              le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)) = true) := by
          intro hh
          apply hc
          rw [Bool.and_eq_true, decide_eq_true_eq]
          exact hh
        obtain ⟨hk3, hk1, hk2⟩ := hkeep hnot
        rw [hk1, hk2, hk3]
        refine ⟨hw1, hw2, ?_⟩
        rw [hw3]
        omega

/-- The window facts `snd_sync_go` takes (`hupd`, `hkeep`), from the in-range
ACK conclusions of `arrive_ack_with_sync_total_persist_spec` (`take_window`):
`pos` is SEG.SEQ lifted against RCV.NXT, `ack` SEG.ACK lifted against SND.UNA.
On the stale branch the case "SND.WL1 and SND.WL2 already name this segment"
cannot occur, since that segment would pass the update test; an ACK below
SND.UNA leaves the window, which is the same as taking `A - U = 0` off. -/
theorem take_window_go_facts {c c' : conn.Conn Bf Rn} {x : Rx} {pos ack : U64} {wv : Nat}
    (hpos : UInt32.ofNat pos.val = x.seg.header.seq)
    (hack : UInt32.ofNat ack.val = x.seg.header.ack)
    (hin : c.send.una.val ≤ ack.val →
      ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
        (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
         TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = true →
        c'.send.window.val = wv * 2 ^ c.agreed.send_shift.val ∧
        c'.send.wl1 = pos ∧ c'.send.wl2 = ack) ∧
      ((TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
        (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
         TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) = false →
        c'.send.window.val = (if c.send.wl1 = pos ∧ c.send.wl2 = ack then c.send.window.val
          else c.send.window.val - (ack.val - c.send.una.val)) ∧
        c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2))
    (hbelow : ack.val < c.send.una.val →
      c'.send.window = c.send.window ∧ c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) :
    let newer := lt32 (UInt32.ofNat c.send.wl1.val) x.seg.header.seq ||
      (UInt32.ofNat c.send.wl1.val == x.seg.header.seq &&
        le32 (UInt32.ofNat c.send.wl2.val) x.seg.header.ack)
    (c.send.una.val ≤ ack.val → newer = true →
      c'.send.window.val = wv * 2 ^ c.agreed.send_shift.val ∧
      UInt32.ofNat c'.send.wl1.val = x.seg.header.seq ∧ c'.send.wl2.val = ack.val) ∧
    (¬ (c.send.una.val ≤ ack.val ∧ newer = true) →
      c'.send.window.val = c.send.window.val - (ack.val - c.send.una.val) ∧
        c'.send.wl1 = c.send.wl1 ∧ c'.send.wl2 = c.send.wl2) := by
  intro newer
  have hnew : newer = (TcpProtoSpec.lt32 (UInt32.ofNat c.send.wl1.val) (UInt32.ofNat pos.val) ||
      (decide (UInt32.ofNat c.send.wl1.val = UInt32.ofNat pos.val) &&
       TcpProtoSpec.le32 (UInt32.ofNat c.send.wl2.val) (UInt32.ofNat ack.val))) := by
    simp only [newer, hpos, hack]
    by_cases h : UInt32.ofNat c.send.wl1.val = x.seg.header.seq <;> simp [h]
  refine ⟨fun hle hn => ?_, fun hnot => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := (hin hle).1 (hnew ▸ hn)
    exact ⟨h1, by rw [h2, hpos], by rw [h3]⟩
  · by_cases hle : c.send.una.val ≤ ack.val
    · have hf : newer = false := by
        cases h : newer
        · rfl
        · exact absurd ⟨hle, h⟩ hnot
      obtain ⟨h1, h2, h3⟩ := (hin hle).2 (hnew ▸ hf)
      refine ⟨?_, h2, h3⟩
      rw [h1]
      split
      · rename_i heq
        exfalso
        obtain ⟨e1, e2⟩ := heq
        have : newer = true := by
          rw [hnew, e1, e2]
          have hle32 : TcpProtoSpec.le32 (UInt32.ofNat ack.val) (UInt32.ofNat ack.val) = true := by
            simp [TcpProtoSpec.le32]
          simp [hle32]
        rw [hf] at this
        cases this
      · rfl
    · obtain ⟨h1, h2, h3⟩ := hbelow (by omega)
      refine ⟨?_, h2, h3⟩
      rw [h1]
      omega

end TcpLayerTopDataGeneralGoAckSnd
