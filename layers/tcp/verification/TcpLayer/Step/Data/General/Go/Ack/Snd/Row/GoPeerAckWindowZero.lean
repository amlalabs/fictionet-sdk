import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Seq
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Rto.Rfc.DeferredSynR2Readback
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open fictionet_layer_tcp
open TcpLayerTopInv
open TcpLayerTopDataGeneralGoLog TcpLayerTopDataGeneralGoAckSnd
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralRxBridge
open TcpLayerAcceptable (lifted)

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGoAckSndRow

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- SND.WND with SND.WL1 and SND.WL2 (`sndState`'s `wnd`) and the effective
send width after the accepted ACK `go_snd_sync` reads, when SEG.ACK = SND.UNA:
the step neither moves SND.UNA nor removes octets, so the window is the
segment's (SEG.SEQ, SEG.ACK, SEG.WND scaled by the row's send shift) exactly
when the segment is newer than the last update, "SND.WL1 < SEG.SEQ or
(SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)" (RFC 9293 §3.10.7.4 fifth check),
with SND.WL1 and SND.WL2 the row's (`RowMatchesInc.snd_sync`), and the old
log's otherwise. `peerAckWindow` follows: on the old log it is SND.UNA with
the last window; on the new one the segment's scaled window when newer, and
the old log's otherwise. -/
theorem go_peerAckWindow (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val) :
    let newer := lt32 (UInt32.ofNat c.send.wl1.val) arv.segment.header.seq ||
      (UInt32.ofNat c.send.wl1.val == arv.segment.header.seq &&
        le32 (UInt32.ofNat c.send.wl2.val) arv.segment.header.ack)
    let w := sg.window.val * 2 ^ c.agreed.send_shift.val
    let st := sndState (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto
    st.wnd = (if newer then some (arv.segment.header.seq, arv.segment.header.ack, w)
      else (sndState inc.agreed inc.proto).wnd) ∧
    (newer = true → st.effWnd = w) ∧
    (∃ w0, peerAckWindow inc.agreed inc.proto = some (UInt32.ofNat c.send.una.val, w0)) ∧
    peerAckWindow (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto =
      (if newer then some (UInt32.ofNat c.send.una.val, w)
        else peerAckWindow inc.agreed inc.proto) := by
  intro newer w st
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  obtain ⟨hs_iss, hs_una, hs_nxt, hs_sa, -, hs_wnd, -⟩ := hm.snd_sync hft hiss_max
  have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
  have hU : 4294967296 ≤ c.send.una.val := by
    have := env.iss_lo; have := env.iss_le_una; omega
  have hw32 : c.send.una.val % 4294967296 < 4294967296 := Nat.mod_lt _ (by decide)
  have hlU : lifted c.send.una.val (c.send.una.val % 4294967296) = c.send.una.val :=
    (TcpLayerAcceptable.at_next _ _ hU hw32).mpr rfl
  obtain ⟨hofA, -, hle32, hnxt32, -⟩ :=
    TcpLayerTopDataGeneralGoAckSeq.lifted_ack_cmp c.send.una.val c.send.max.val
      c.send.max_window.val (c.send.una.val % 4294967296) hU env.una_le_max (by have := env.flight_le; omega)
      env.max_window_le hw32 (by rw [hlU]; omega) (by rw [hlU]; exact env.una_le_max)
  rw [hlU] at hofA hle32
  have hofU : UInt32.ofNat (c.send.una.val % 4294967296) = UInt32.ofNat c.send.una.val := hofA.symm
  rw [hofU] at hle32 hnxt32
  have hxseg : x.seg = arv.segment := by show x.arrival.segment = _; rw [hxa]
  have hwnd_some : (sndState inc.agreed inc.proto).wnd.isSome = true :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked _ _
      (by rw [hs_sa]; exact decide_eq_true hsa)
  obtain ⟨wl1₀, wl2₀, wnd₀, hw0⟩ : ∃ a b d, (sndState inc.agreed inc.proto).wnd = some (a, b, d) := by
    cases h : (sndState inc.agreed inc.proto).wnd with
    | none => rw [h] at hwnd_some; cases hwnd_some
    | some v => exact ⟨v.1, v.2.1, v.2.2, rfl⟩
  obtain ⟨hw1, hw2, -⟩ := hs_wnd (by rw [hest]; intro h; cases h) wl1₀ wl2₀ wnd₀ hw0
  have hst' : st = sndStep inc.agreed (sndState inc.agreed inc.proto) (inc.proto, .received x) := by
    show sndState _ (procInc inc (.received x m :: [])).proto = _
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]
    exact (TcpLayerTopDataGeneralGoAckObs.observers_after inc.agreed inc.proto x _
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (es := []) (by simp))).1
  have hpw : peerWindow x.seg (sndShiftNow inc.agreed inc.proto) = w := by
    unfold peerWindow
    have : x.seg.isSyn = false := by unfold Segment.isSyn; rw [hxseg]; simp [hsyn]
    have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
    have hxwin : x.seg.header.window.toNat = sg.window.val := by
      rw [hxseg, hseg.window]
      simp only [UInt16.toNat_ofNat']
      have h2 : (2 : Nat) ^ 16 = 65536 := by decide
      rw [h2]
      exact Nat.mod_eq_of_lt hw_lt
    rw [this, hshift, hxwin]; rfl
  have hisSome : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hs_iss]; rfl
  have hsa_true : (sndState inc.agreed inc.proto).synAcked = true := by
    rw [hs_sa]; exact decide_eq_true hsa
  have hackx : x.seg.header.ack = UInt32.ofNat c.send.una.val := by rw [hxseg]; exact hak
  have hackfx : x.seg.header.flags.ack = true := by rw [hxseg]; exact hack
  have hnewer : (lt32 wl1₀ x.seg.header.seq || (wl1₀ == x.seg.header.seq &&
      le32 wl2₀ x.seg.header.ack)) = newer := by
    rw [hw1, hw2, hxseg]
  have hstep : st = { sndState inc.agreed inc.proto with
      una := (sndState inc.agreed inc.proto).una
      synAcked := true
      wnd := if newer then some (x.seg.header.seq, x.seg.header.ack, w)
        else (sndState inc.agreed inc.proto).wnd
      effWnd := if newer then w else (sndState inc.agreed inc.proto).effWnd
      maxWnd := max (sndState inc.agreed inc.proto).maxWnd w } := by
    rw [hst']
    unfold sndStep
    simp only [hact, hackfx, hisSome, beq_self_eq_true, Bool.and_self, ↓reduceIte, hpw]
    rw [hackx, hs_una, hs_nxt, TcpProtoSpec.SendStream.lt32_self, hle32, hnxt32, hsa_true, hw0]
    have hnewer' : (lt32 wl1₀ x.seg.header.seq || (wl1₀ == x.seg.header.seq &&
        le32 wl2₀ (UInt32.ofNat c.send.una.val))) = newer := by rw [← hackx]; exact hnewer
    simp only [hnewer', le_refl, decide_true, Bool.false_and, Bool.not_true, Bool.false_or,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Bool.true_or, Bool.and_true]
  have hwnd' : st.wnd = (if newer then some (arv.segment.header.seq, arv.segment.header.ack, w)
      else (sndState inc.agreed inc.proto).wnd) := by
    rw [hstep, ← hxseg]
  have huna' : st.una = (sndState inc.agreed inc.proto).una := by rw [hstep]
  refine ⟨hwnd', fun hn => by rw [hstep, hn]; rfl, ⟨wnd₀, ?_⟩, ?_⟩
  · unfold peerAckWindow; rw [hw0, hs_una]; rfl
  · show st.wnd.map (fun v => (st.una, v.2.2)) = _
    rw [hwnd', huna', hs_una]
    cases newer
    · simp only [Bool.false_eq_true, ↓reduceIte]
      unfold peerAckWindow; rw [hs_una]
    · simp only [↓reduceIte, Option.map_some]

#print axioms go_peerAckWindow

/-- A zero window the new log's `peerAckWindow` names, after the accepted
ACK with SEG.ACK = SND.UNA (`go_peerAckWindow`): its SND.UNA is the row's,
and either the old log named the same zero window or the segment's window,
which the row `c'` holds as its send width (`go_snd_sync`), is zero. -/
theorem go_peerAckWindow_zero (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hest : c.state = .Established)
    (hsa : c.send.iss.val < c.send.una.val)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hsend : c'.send = c2.send)
    (hft' : HasFourTuple c'.state) (htw' : c'.state ≠ .TimeWait)
    (hiss : c'.send.iss = c.send.iss)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max) (b : UInt32)
    (hz : peerAckWindow (procInc inc [.received x m]).agreed (procInc inc [.received x m]).proto =
      some (b, 0)) :
    b = UInt32.ofNat c'.send.una.val ∧
      (peerAckWindow inc.agreed inc.proto = some (b, 0) ∨ c'.send.window.val = 0) := by
  obtain ⟨hwnd', heff, ⟨w0, hold⟩, hnew⟩ :=
    go_peerAckWindow (m := m) lwB lwE env hm hest hsa hshift hseg hsyn hack hxa hact hak
  have hiss_max : c.send.iss.val < c.send.max.val := by have := env.una_le_max; omega
  have hiss' : c'.send.iss.val < c'.send.max.val := by rw [hiss, hmax]; exact hiss_max
  have hsync := go_snd_sync (m := m) lwB lwE env hm (Or.inl hest) hsa hshift hseg hsyn hack hxa hact hgo
    hsend hft' hiss'
  dsimp only at hsync hwnd' heff hnew
  obtain ⟨-, -, -, -, -, hsw, -⟩ := hsync
  rw [hnew] at hz
  rw [huna]
  split at hz
  · rename_i hn
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, hw⟩ := hz
    refine ⟨rfl, Or.inr ?_⟩
    rw [hn] at hwnd'
    simp only [↓reduceIte] at hwnd'
    obtain ⟨-, -, hsw3⟩ := hsw htw' _ _ _ hwnd'
    rw [← hsw3, heff hn, hw]
  · rw [hold] at hz
    simp only [Option.some.injEq, Prod.mk.injEq] at hz
    obtain ⟨rfl, rfl⟩ := hz
    exact ⟨rfl, Or.inl hold⟩

#print axioms go_peerAckWindow_zero

end TcpLayerTopDataGeneralGoAckSndRow
