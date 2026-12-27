import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckSackNew
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.Row.Sack

/-! # The scoreboard clauses across the ACK stage

`ack_sack` carries `RowSackCong` over a processed ACK: the scoreboard against the history of SACK
blocks, and the count of ACKs with a new block against the log's. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopAssembly TcpLayerTopInv
open TcpLayerTopCloseArriveDuePlus (IsCloseOrOpenState)
open TcpLayerTopDataGeneralClassify TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (ProcOut)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralRx (openRx)
open TcpLayerTopOpenGoFacts
open TcpLayerTopRowSack TcpLayerTopRowsInvPlus

set_option autoImplicit false

namespace TcpLayerTopOpenGoRowRecords

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog hes

/-- The scoreboard after the ACK stage against the history after the arrival. `ack_sack_news` gives
the scoreboard with the segment's blocks added, and what is left of it when the runs up to the new
SND.UNA are pruned. The history gains the same blocks and keeps those that end past the new SND.UNA
(`sackedBlocks_snoc_ack`); the reactions keep it (`sackedBlocks_append`). -/
theorem ack_sack {ds : fictionet_proto_tcp.segment.Summary}
    (hrep : TcpSegmentRfc.Rep ds arv.segment.options)
    (hsackArg : (sack = ds.sack ∧ sack_len = ds.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ ds.sack_len = 0#u8)))
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true)
    (first : TcpLayerTopRowSack.FirstOwed (runsLaw laws) c2 inc') :
    RowSackCong (runsLaw laws) c2 inc' := by
  have hsc := hrec.2.2.2
  have hft := hst.four
  have hagreed := go_agreed henv hout
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hackX : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  obtain ⟨ack, prepared, hasSack, learned, -, news⟩ := ack_sack_news hR hRows hslot hst hcs hm hrec
    henv hack hact (by rw [hx]; exact segment) hackX (by rw [hx]; exact hrep) hsackArg
  obtain ⟨huna', -, -, -, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, -, -, inOrder, flight, -⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, -, -, upper, -, -, -, una, -⟩ := ack_stage henv hack
  -- SND.UNA goes from `U` to `U'`, SND.MAX is `M`
  have hspan : c.send.max.val - c.send.una.val < 2147483648 := by omega
  have hUU : c.send.una.val ≤ c2.send.una.val := by rw [una]; split <;> omega
  have hU'M : c2.send.una.val ≤ c.send.max.val := by rw [una]; split <;> omega
  -- the history after the arrival and its reactions
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have neutral : ∀ e ∈ es, (∀ y m', e ≠ .received y m') ∧ ∀ t, e ≠ .timerExpired t := by
    intro e member
    rcases hes e member with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;>
      exact ⟨fun _ _ => nofun, fun _ => nofun⟩
  have count : sackDupAcks inc'.agreed (entries inc'.log) =
      sackDupAcks inc.agreed (entries inc.log ++ [.received x m]) := by
    rw [hagreed, hlog', TcpLayerTopRowSackDup.sackDupAcks_append_neutral _ _ _ neutral]
  have hhist : sackedBlocksSinceRto inc'.agreed (entries inc'.log) =
      (sackedBlocksSinceRto inc.agreed (entries inc.log) ++
        (if sackAgreed (proj (entries inc.log)) then x.seg.sackValues.flatten.filter
          (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else [])).filter
        (fun b => lt32 (UInt32.ofNat c2.send.una.val) b.right) := by
    rw [hagreed, hlog', sackedBlocks_append _ _ _ (fun e member => (neutral e member).2)
      fun e member y m' same => absurd same ((neutral e member).1 y m')]
    exact TcpLayerTopRowSackNative.sackedBlocks_snoc_ack inc.agreed (entries inc.log) x m hact
      hackX henv.snd_una henv.snd_nxt huna'
  obtain ⟨hinv1, hok1, hcov1, -⟩ := news.board
  have cut := news.cut
  rw [← news.una] at cut
  -- the history after the step: the old history and the added blocks ending past `U'`
  have hmem : ∀ blk, blk ∈ sackedBlocksSinceRto inc'.agreed (entries inc'.log) ↔
      blk ∈ sackedBlocksSinceRto inc.agreed (entries inc.log) ++
        (if sackAgreed (proj (entries inc.log)) then x.seg.sackValues.flatten.filter
          (TcpLayerTopRowSackNative.specValid c.send.una.val c.send.max.val) else []) ∧
        c2.send.una.val < c.send.una.val +
          TcpLayerTopRowSackMerge.seqOff c.send.una.val blk.right := by
    intro blk
    rw [hhist, List.mem_filter]
    exact and_congr_right fun member =>
      TcpLayerTopRowSackNative.lt32_right_iff hUU hU'M hspan blk.right (hok1.right blk member)
  refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, fun _ => ?_, first,
    fun _ => by rw [count]; exact news.dups smax (hsc.sack_dups hft) m,
    fun _ => news.dups_idle smax (hsc.sack_dups_idle hft)⟩
  · -- every octet of the board: on `sk1`, so on the old board or in an added block
    intro q hq p l1 l2
    obtain ⟨hq1, hw⟩ := cut.kept q hq
    have hw1 := hinv1.within q hq1
    rcases hcov1 p ⟨q, hq1, l1, l2⟩ with ⟨r0, hr0, m1, m2⟩ | ⟨blk, hb, b1, b2⟩
    · obtain ⟨blk, hb, e1, e2⟩ := hsc.sack_board hft r0 hr0 p m1 m2
      have hr := hok1.right blk (List.mem_append_left _ hb)
      have hlt := TcpLayerTopRowSackNative.lt_off_of_lt32 (U := c.send.una.val)
        (M := c.send.max.val) blk.right (by omega) (by omega) hspan hr.2 e2
      exact ⟨blk, (hmem blk).mpr ⟨List.mem_append_left _ hb, by omega⟩, e1, e2⟩
    · have hbH := List.mem_append_right (sackedBlocksSinceRto inc.agreed (entries inc.log)) hb
      have hr := hok1.right blk hbH
      exact ⟨blk, (hmem blk).mpr ⟨hbH, by omega⟩,
        TcpLayerTopRowSackNative.covered_of_off blk b1 b2 hspan hr.2⟩
  · intro blk hb
    rw [smax]
    exact TcpLayerTopRowSack.right_after_prune hUU hU'M (fun b hb' => (hmem b).mp hb')
      hok1.right blk hb
  · intro q hq hlt p l1 l2
    exact TcpLayerTopRowSack.above_after_prune hUU (fun q member _ => (cut.kept q member).1) (fun b hb hl => (hmem b).mpr ⟨hb, hl⟩)
      hok1.above q hq hlt p l1 l2
  · intro blk hb h0 h1
    exact TcpLayerTopRowSack.hist_after_prune hUU hU'M hspan hinv1.apart cut.marker cut.gone
      (fun b hb' => (hmem b).mp hb') hok1.right hok1.hist blk hb h0 h1
  · exact TcpLayerTopRowSack.crossedSackCovered_after_prune hUU hinv1.apart cut.marker
      (fun q member => (cut.kept q member).2) cut.gone (fun block h => (hmem block).mp h) hok1.crossed hok1.hist

end Go
end TcpLayerTopOpenGoRowRecords
