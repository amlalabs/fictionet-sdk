import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Row.Unsent.RowWritten
import TcpLayer.Lemmas.Timers.Row.Unsent.UnsentRel.UnsentOnTime
import TcpLayer.Lemmas.Timers.Row.Unsent.UnsentRel.UnsentRowRelOfCond
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopTimersRowUnsent: timerRowUnsent_of_cond -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built
  prepare_some_spec)
open TcpLayerTopTimersBurst (unsentAfterSent planOccupies refused_after_sent_eq rowAtClock_same rowAtClock_result_same)
open TcpLayerTopTimersBurstSent (SentCursor unsent_chosen_row_initial_count)
open TcpLayerTopTimersReset (calls_time_le_clock effNow_eq_clock nonDecreasing_append_singleton)
open TcpLayerTopDataRelOnTime (recoverable_of_tcpTopInv_step)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

variable {cookieKey : Option TcpCookieKey}

/-! ## Section 5: Exported `timerRowUnsent_of_cond` theorem -/

section Section5_TimerRowUnsent

variable {cookieKey : Option TcpCookieKey}

local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l

local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}

/-- Conditional assembly discharge for `timerRowUnsent` (in
`TcpLayer/Top/Assembly/Discharges/`): given the
per-segment `UnsentSentCond` obligations on the concrete chosen row,
`Layer.unsent` succeeds on `.Row at_` and preserves `TcpTopRel`, `At`, and `OnTime`. -/
theorem timerRowUnsent_of_cond
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (hRel : TcpTopRel mem laws config key cookieKey s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (f : Nr)
    (hcond : ∀ {row after row' : conn.Conn Bf Rn} {cs : Nat → List (Inc Msg)}
        {init : List (Inc Msg)} {inc : Inc Msg} {out' : Slice U8} {seg : TcpProtoSpec.Segment}
        {tos : U8} {hop : Option U8} {endSeq : U64} {s'' : Tcp M Bf Rn Rw Ow},
      SlotSome mem s' at_ row →
      TcpLayerTopTimersBurstHost.PreparedRowReady
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len →
      tx_ip_fields
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan = ok (tos, hop) →
      send_of_with row.ends.network hd.len tos hop = ok hd.requested →
      out'.length = hd.len.val →
      TcpProtoSpec.Encodes net⟦row.ends.network⟧ seg ⟪out'.val⟫ →
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val →
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.recv.next.val) →
      seg.data.length = s'.built.plan.text.val →
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 →
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 →
      output.Conn.sent
        mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built (TcpLayerStepClock.effNow s' now) = ok after →
      SlotSome mem s'' at_ row' →
      TcpLayerTopTimersBurstSent.SentCursor row s'.built.plan after endSeq →
      row' = unsentAfterSent (planOccupies s'.built.plan) after →
      s''.clock = TcpLayerStepClock.effNow s' now →
      cs (slotRecordId at_ row) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) (l ++ es) (slotRecordId at_ row) row inc →
      UnsentSentCond mem laws config key cookieKey s' s'' cs init l es now at_ row row' inc out' seg tos hop f)
    [noCookie : NoCookieKey cookieKey] :
    ∃ s'' es', (tcpTakes mem).LayerInst.unsent s' now f = ok s'' ∧
      TcpTopRel mem laws config key cookieKey s'' (l ++ es ++ es')
        (h ++ [.down (.request hd.requested), .unsent f]) ∧
      (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).At
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) es' ∧
      OnTime (tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)) (l ++ es) es'
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now)
        ((tcpHostForm config.receive_bytes key (tcpCookieTags cookieKey)).clock (l ++ es) now) := by
  have noCookieEq := noCookie.eq
  subst noCookieEq
  obtain ⟨cs, hreads', hRows', hNB', hDue'⟩ := hRel'.witness
  obtain ⟨row, after, row', tos, hop, out', seg, endSeq, s'',
    hslot, hready, htx_ip, hrq, _, hout'_len, henc, hseq, hack, hlen, hsyn, hfin,
    hunsent, hsent, hcore, hslot', hcursor, hrow'_eq, hclk'', hs_other, hs_cnt,
    hs_ow, hs_os, hs_ol, hs_dm, hs_da, hs_ro, hs_ao, _, hturn, hs_key, hs_gen, hs_ck⟩ :=
    unsent_row_written now hd at_ hRel hprep hsel hRel' f
  obtain ⟨inc, hgl, hmatch0, _⟩ := ((hRows'.slot_wf at_ row hslot).connected hready.live).matched
  have hne_cs : cs (slotRecordId at_ row) ≠ [] := fun h0 => by rw [h0] at hgl; cases hgl
  obtain ⟨init, last, hsplit⟩ := (List.eq_nil_or_concat (cs (slotRecordId at_ row))).resolve_left hne_cs
  rw [List.concat_eq_append] at hsplit
  have hlast : last = inc := by
    rw [hsplit] at hgl; simp at hgl; exact hgl
  have hcs_nm : cs (slotRecordId at_ row) = init ++ [inc] := by rw [hsplit, hlast]
  let cond := hcond hslot hready htx_ip hrq hout'_len henc hseq hack hlen hsyn hfin
    hsent hslot' hcursor hrow'_eq hclk'' hcs_nm hmatch0
  obtain ⟨hRel2, hAt2, hOn2⟩ := unsent_row_rel_of_cond now hd at_ hRel' hreads' hRows' hNB' hDue'
    hslot hready hrq hout'_len hsent hcore hrow'_eq hslot' hclk'' hs_other hs_cnt
    hs_ow hs_os hs_ol hs_dm hs_da hs_ro hs_ao hturn hs_key hcs_nm hmatch0 cond (hs'_gen := hs_gen)
  exact ⟨s'', [CallsEv.unsentSeg (slotRecordId at_ row) inc.pair cond.tx cond.more (tcpIpRefusalOf f)],
    hunsent, hRel2, hAt2, hOn2⟩

end Section5_TimerRowUnsent

#print axioms timerRowUnsent_of_cond

end TcpLayerTopTimersRowUnsent
