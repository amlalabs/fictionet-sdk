import TcpLayerTopDataGeneralProcHost
import TcpLayerTopDataGeneralClassify

/-! # The processed row of an open-row arrival: statement (`TcpLayerTopDataGeneralGo`)

`ProcOut`: what the row-level half of a `.process` arrival hands the host
step (`TcpLayerTopDataGeneralProcHost.arrive_process_step_rel`): the burst
`rest` after `procEv nm inc.pair x m`, the record's new last log `inc'` with
the host's reading of the new log, the record's ACK deadlines after the
events, and the row `row'` with every per-slot clause (`ProcRowOk`). The
report part says whether the burst queued an urgent report (`urg`).

`GoStep`: the statement of the row-level half on an ESTABLISHED, FIN-WAIT-1,
FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK row whose segment passed the
ACK check (`arrive_ack_with` answered `Go`) and ran the rest of
`arrive_open_general_with`: the receiver's decision is `.process`, it meets
`RecvOk`, and the processed row meets `ProcOut`.

`arrive_process_step_rel_of_out`: `ProcOut` with no queued report gives the
host step.

`aogw_go_tail`: what `arrive_open_general_with` does after `arrive_ack_with`
answered `Go`, read from the translated body: `heard`, `note_timestamp` on an
acceptable segment with Timestamps on, the ECN steps (`tailEcn`), `arrive_text`,
and on an acceptable segment the final `owes` (`tailOwes`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

/-- The row `row` with its urgent report set to `n` (`reports.urgent`, `urgent_remaining`). -/
def UrgentSet {Bf Rn : Type} (row row' : conn.Conn Bf Rn) (n : Nat) : Prop :=
  row'.reports.pending = true ∧
  row'.reports.close = row.reports.close ∧
  row'.reports.icmp = row.reports.icmp ∧
  row'.reports.r1 = row.reports.r1 ∧
  row'.reports.urgent = true ∧
  row'.reports.urgent_remaining.val = n

/-- The row-level half of a `.process` arrival on slot `at_` (row `row` before,
`row'` after; record `nm := slotRecordId at_ row` with logs `init ++ [inc]`
under `cs`), as the host step takes it. `t` is the call's clock. -/
structure ProcOut {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (laws : TcpStorageLaws mem) (config : memory.Config) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (cs : Nat → List (Inc Msg)) (l : List (CallsEv Msg)) (t : Nat)
    (at_ : Usize) (row row' : conn.Conn Bf Rn) (init : List (Inc Msg)) (inc : Inc Msg)
    (x : Rx) (m : RecvMore) (rest : List (CallsEv Msg)) (inc' : Inc Msg) (urg : Option Nat) :
    Prop where
  time : x.t = t
  rest_internal : ∀ e ∈ rest, IsInternalConnEv (slotRecordId at_ row) x.t e
  rest_reports : ∀ e ∈ rest, ∀ r, e = .queueReport (slotRecordId at_ row) x.t r →
    ∃ n, urg = some n ∧ r = .urgent n
  rest_urgent : ∀ n, urg = some n →
    (rest.filter fun e => match e with | .queueReport .. => true | _ => false) =
      [.queueReport (slotRecordId at_ row) x.t (.urgent n)]
  reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
    (toHostLog (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest))
    (Function.update cs (slotRecordId at_ row) (init ++ [inc']))
  carried : inc'.carried = inc.carried
  syns : TcpProtoSpec.crossingSyns inc'.proto = false →
    (∀ s1 ∈ TcpProtoSpec.ourSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.ourSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty) ∧
    (∀ s1 ∈ TcpProtoSpec.peerSyns inc'.proto, ∀ s2 ∈ TcpProtoSpec.peerSyns inc'.proto,
      s1.wsValues.isEmpty = s2.wsValues.isEmpty)
  acks : (tcpHostForm config.receive_bytes key).Recoverable l t →
    AckDeadlinesOkCalls (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest)
        (slotRecordId at_ row) inc'.agreed inc'.proto ∧
      ∀ idx r, inc'.proto[idx]? = some (.received r) →
        needsAck inc'.agreed (inc'.proto.take idx) r = true →
        r.t + ackDelayMs ≤ t →
        ∃ k tx, idx < k ∧ k < inc'.proto.length ∧ inc'.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc'.agreed (inc'.proto.take idx) r tx = true
  gen : row'.generation = row.generation
  ends : row'.ends = row.ends
  not_closed : row'.state ≠ .Closed
  not_listen : row'.state ≠ .Listen
  now_le : row'.now.val ≤ t
  deferred : (row'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
    (row.cold_mask.val &&& conn.COLD_DEFERRED.val)
  reports_none : urg = none →
    row'.reports.pending = row.reports.pending ∧ rowPendingReports row' = rowPendingReports row
  reports_some : ∀ n, urg = some n → UrgentSet row row' n
  advice : row'.retrans.negative_advice_owed = row.retrans.negative_advice_owed
  ok : ProcRowOk mem laws config key s'
    (l ++ procEv (slotRecordId at_ row) inc.pair x m :: rest) at_ row' inc'

/-- `ProcOut` with no queued report gives the host step. -/
theorem arrive_process_step_rel_of_out {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64} {b : Bl}
    {at_ : Usize} {row row' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc inc' : Inc Msg}
    {x : Rx} {m : RecvMore} {rest : List (CallsEv Msg)}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ row)
    (hft : HasFourTuple row.state)
    (hcs_nm : cs (slotRecordId at_ row) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (hb : tcpReading.below (downs h) (.record b) =
      .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (x.input m)))
    (hout : ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
      at_ row row' init inc x m rest inc' none)
    (hs'_clk : s'.clock.val = max now.val s.clock.val)
    (hs'_owed : s'.owed = s.owed)
    (hs'_start : s'.owed_start = s.owed_start)
    (hs'_len : s'.owed_len = s.owed_len)
    (hs'_key : s'.key = s.key)
    (hs'_turn : s'.turn = s.turn)
    (hs'_rep : s'.reports_owed = s.reports_owed)
    (hs'_adv : s'.advice_owed = s.advice_owed)
    (hs'_dm : s'.deferred_mask = s.deferred_mask)
    (hs'_da : s'.deferred_at = s.deferred_at)
    (hs'_cnt : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (hs'_other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (hs'_at : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some row')) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let es := procEv (slotRecordId at_ row) inc.pair x m :: rest
    TcpTopRel mem laws config key s' (l ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r l es t t := by
  have hclk_t : (tcpHostForm config.receive_bytes key).clock l now = max now.val s.clock.val := by
    unfold tcpHostForm HostCalls.form; dsimp only [Rfc.clock]
    have hlat : (tcpHostForm config.receive_bytes key).latest l = s.clock.val :=
      hrel.clock_inv.clock_eq.symm
    change max now.val ((tcpHostForm config.receive_bytes key).latest l) = max now.val s.clock.val
    rw [hlat]
  refine TcpLayerTopDataGeneralProcHost.arrive_process_step_rel (cs' :=
      Function.update cs (slotRecordId at_ row) (init ++ [inc'])) (init := init)
    hrel hR hRows hNB hDue hslot hft hcs_nm hmatch0 hout.time hb hout.rest_internal ?_
    (by simp) (fun n hn => by simp [Function.update, hn]) hout.reads hout.carried hout.syns
    hout.acks hs'_clk hs'_owed hs'_start hs'_len hs'_key hs'_turn hs'_rep hs'_adv hs'_dm hs'_da
    hs'_cnt hs'_other hs'_at hout.gen hout.ends hout.not_closed hout.not_listen
    (by rw [hs'_clk, ← hclk_t]; exact hout.now_le) hout.deferred (hout.reports_none rfl)
    hout.advice hout.ok
  intro e he r hr
  obtain ⟨n, hn, -⟩ := hout.rest_reports e he r hr
  cases hn

/-- The row-level half of an open-row arrival that passed the ACK check. The
row `c` in slot `at_` (already stepped to the call's clock `t`) is in
ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or LAST-ACK
(`OpenEnv`); the segment `sg` decodes to `arv.segment`, is not a SYN the
host ignores and does not cross a SYN,ACK; it passed RFC 7323's checks
(no PAWS rejection, no missing TSopt), carries <ACK> without <RST> or
<SYN>; `arrive_ack_with` answered `Go` and `arrive_open_general_with` left
the row `c'`. The host `s'` holds `c'` at `at_` at clock `t`, owing reports
as the host sets it. Then the decision `.process` (with the CE mark taken,
the queue left and the RTT sample of the run) meets `RecvOk`, and the
processed row meets `ProcOut`. -/
def GoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    (ce = true → arv.ce = true) →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.reports_owed = (s.reports_owed || c'.reports.pending) →
    ∃ ceHon q samp m rest inc' urg,
      let x := openRx c c.now.val bts arv .process ceHon q samp
      RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x ∧
      ProcOut mem laws config key s' cs l ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' urg

/-! ## The `Go` tail of `arrive_open_general_with` -/

section GoTail

open TcpLayerArrive (ok_inj bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)

private theorem stamps_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.Stamps) (b : Bool)
    (h : (match c.agreed.stamps with
          | conn.Stamps.Off => (ok (conn.Stamps.Off, false) : Result (conn.Stamps × Bool))
          | conn.Stamps.On => ok (conn.Stamps.On, true)) = ok (s, b)) :
    s = c.agreed.stamps ∧ b = (match c.agreed.stamps with | .On => true | .Off => false) := by
  cases hst : c.agreed.stamps <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); exact ⟨e.1.symm, by simp [e.2]⟩)

private theorem ecn_match_eq {B E : Type} (c : conn.Conn B E) (e : conn.Ecn) (b : Bool)
    (h : (match c.agreed.ecn with
          | conn.Ecn.Off => (ok (conn.Ecn.Off, false) : Result (conn.Ecn × Bool))
          | conn.Ecn.On => ok (conn.Ecn.On, true)) = ok (e, b)) :
    e = c.agreed.ecn ∧ (b = true ↔ c.agreed.ecn = .On) := by
  cases hst : c.agreed.ecn <;> simp only [hst] at h <;>
    (have e' := Prod.mk.inj (ok_inj h); refine ⟨e'.1.symm, ?_⟩; rw [← e'.2]; simp)

private theorem step_match_eq (step : arrive.Step) (b : Bool)
    (h : (match step with
          | arrive.Step.Go => (ok true : Result Bool)
          | arrive.Step.Drop => ok false
          | arrive.Step.Reset _ => ok false) = ok b) :
    (b = true ↔ step = .Go) := by
  cases step <;> simp only at h <;> rw [← ok_inj h] <;> simp

private theorem ite_t {α : Type} {p : Bool} {a b : α} (h : p = true) :
    (if p = true then a else b) = a := by rw [h]; rfl

private theorem ite_f {α : Type} {p : Bool} {a b : α} (h : p = false) :
    (if p = true then a else b) = b := by rw [h]; rfl

private theorem cond_false_of (P acc syn ack urg w0 e1 e2 : Bool)
    (hp : P = false)
    (hgo : acc = true ∨ ((w0 && !syn) && ((e1 && (ack || urg)) || (e2 && ack))) = true) :
    (P || (decide (¬ acc = true) && decide (¬
      ((w0 && decide (¬ syn = true)) && ((e1 && (ack || urg)) || (e2 && ack))) = true))) = false := by
  subst hp
  revert hgo
  cases acc <;> cases syn <;> cases ack <;> cases urg <;> cases w0 <;> cases e1 <;> cases e2 <;>
    decide

/-- ECN is on (`agreed.ecn`). -/
def ecnB (e : conn.Ecn) : Bool := match e with | .On => true | .Off => false

private theorem ecn_bool_eq {e : conn.Ecn} {b : Bool} (h : b = true ↔ e = .On) : b = ecnB e := by
  cases b <;> cases e
  · rfl
  · exact absurd rfl (fun hh => Bool.false_ne_true (h.mpr hh))
  · exact absurd (h.mp rfl) (fun hh => by cases hh)
  · rfl

private theorem state_match_eq {B E : Type} (c : conn.Conn B E) (s : conn.State) (b : Bool)
    (h : (match c.state with
          | conn.State.Closed => (ok (conn.State.Closed, true) : Result (conn.State × Bool))
          | conn.State.Listen => ok (conn.State.Listen, false)
          | conn.State.SynSent => ok (conn.State.SynSent, false)
          | conn.State.SynReceived => ok (conn.State.SynReceived, false)
          | conn.State.Established => ok (conn.State.Established, false)
          | conn.State.FinWait1 => ok (conn.State.FinWait1, false)
          | conn.State.FinWait2 => ok (conn.State.FinWait2, false)
          | conn.State.CloseWait => ok (conn.State.CloseWait, false)
          | conn.State.Closing => ok (conn.State.Closing, false)
          | conn.State.LastAck => ok (conn.State.LastAck, false)
          | conn.State.TimeWait => ok (conn.State.TimeWait, false)) = ok (s, b)) :
    s = c.state ∧ (b = true ↔ c.state = .Closed) := by
  cases hst : c.state <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem fin_match_eq {B E : Type} (c : conn.Conn B E) (f : conn.Fin) (b : Bool)
    (h : (match c.send.fin with
          | conn.Fin.None => (ok (conn.Fin.None, true) : Result (conn.Fin × Bool))
          | conn.Fin.Queued => ok (conn.Fin.Queued, false)
          | conn.Fin.Sent _ => ok (c.send.fin, false)) = ok (f, b)) :
    f = c.send.fin ∧ b = (match c.send.fin with | .None => true | _ => false) := by
  cases hst : c.send.fin <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; simp)

private theorem resend_match_eq {B E : Type} (c : conn.Conn B E) (r : conn.Resend) (b : Bool)
    (h : (match c.resend with
          | conn.Resend.No => (ok (conn.Resend.No, true) : Result (conn.Resend × Bool))
          | conn.Resend.First => ok (conn.Resend.First, false)
          | conn.Resend.Lost => ok (conn.Resend.Lost, false)) = ok (r, b)) :
    r = c.resend ∧ b = (match c.resend with | .No => true | _ => false) := by
  cases hst : c.resend <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

private theorem ka_match_eq {B E : Type} (c : conn.Conn B E) (k : conn.KeepAlive) (b : Bool)
    (h : (match c.keep_alive_owed with
          | conn.KeepAlive.No => (ok (conn.KeepAlive.No, false) : Result (conn.KeepAlive × Bool))
          | conn.KeepAlive.Owed => ok (conn.KeepAlive.Owed, true)) = ok (k, b)) :
    k = c.keep_alive_owed ∧ b = (match c.keep_alive_owed with | .Owed => true | .No => false) := by
  cases hst : c.keep_alive_owed <;> simp only [hst] at h <;>
    (have e := Prod.mk.inj (ok_inj h); rw [← e.1, ← e.2]; exact ⟨rfl, rfl⟩)

/-- What raises `owes` at the end of the `Go` tail, from the row `c` and its
`unsent()` value `u`: an ACK owed, unsent octets, a FIN queued or sent, a
resend owed, a keep-alive owed, or our SYN not sent. -/
def tailOwes {B E : Type} (c : conn.Conn B E) (u : U64) : Bool :=
  c.ack_owed || decide (u.val > 0) ||
    (match c.send.fin with | .None => false | _ => true) ||
    (match c.resend with | .No => false | _ => true) ||
    (match c.keep_alive_owed with | .Owed => true | .No => false) ||
    decide (c.send.next = c.send.iss)

/-- The ECN state the `Go` tail leaves on row `c` before the text: `<CWR>`
clears `ece_owed` when ECN is on. -/
def tailEcn {B E : Type} (c : conn.Conn B E) (sg : arrive.Seg) : conn.EcnState :=
  if ecnB c.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr then { c.ecn with ece_owed := false }
  else c.ecn

/-- The `Go` tail of `arrive_open_general_with` on a segment without `<RST>`
or SYN, with `<ACK>`, past the first checks, whose ACK check answered `Go`
from `c2`: `heard`, then `note_timestamp` when the segment is acceptable and
Timestamps are on, then the ECN steps (`<CWR>` clears `ece_owed`; an IP CE
mark sets it when ECN is on), then `arrive_text`. On an acceptable segment
the run ends with `owes` raised by `tailOwes`, unless the text closed the
row. -/
theorem aogw_go_tail {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (sg : arrive.Seg) (bytes : Slice U8)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (ce : Bool)
    (reply : arrive.Reply) (c' c2 : conn.Conn B E)
    (h : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : missingStamp c sg = false)
    (hpass : ChecksPass iR iM eR eM c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    ∃ L W isAcc c3 c4 c5 c6,
      arrive.segment_length sg = ok L ∧
      conn.Conn.receive_window iR iM eR eM c = ok W ∧
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc ∧
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (isAcc = true → c3.agreed.stamps = .On →
        arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      ((isAcc = true → c3.agreed.stamps = .Off) → c4 = c3) ∧
      (ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with ecn := { tailEcn c4 sg with ece_owed := true } } = ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) → c5 = { c4 with ecn := tailEcn c4 sg }) ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      (isAcc = true → reply = .None ∧
        (c6.state = .Closed → c' = c6) ∧
        (c6.state ≠ .Closed → ∃ u, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
          c' = { c6 with owes := c6.owes || tailOwes c6 u })) := by
  unfold arrive.Conn.arrive_open_general_with at h
  rw [has_rst, bind_ok, ite_f hr] at h
  obtain ⟨⟨s_st, b_st⟩, hsb, h⟩ := bind_ok_inv h
  obtain ⟨rfl, rfl⟩ := stamps_match_eq c s_st b_st hsb
  simp only [uncurry_apply_pair] at h
  rw [ite_f (show ((match c.agreed.stamps with | .On => true | .Off => false) &&
      core.option.Option.is_none sg.stamps) = false from hm)] at h
  obtain ⟨L, hL, h⟩ := bind_ok_inv h
  obtain ⟨P, hP, h⟩ := bind_ok_inv h
  have hPv : P = pawsRejects c sg := by
    rw [paws_rejects_eq] at hP; exact (ok_inj hP).symm
  obtain ⟨W, hW, h⟩ := bind_ok_inv h
  obtain ⟨isAcc, hacc, h⟩ := bind_ok_inv h
  obtain ⟨ls, hls, h⟩ := bind_ok_inv h
  obtain ⟨b3, hb3, h⟩ := bind_ok_inv h
  obtain ⟨b4, hb4, h⟩ := bind_ok_inv h
  obtain ⟨b5, hb5, h⟩ := bind_ok_inv h
  obtain ⟨sat, hsat, h⟩ := bind_ok_inv h
  rw [has_syn] at hb3
  rw [has_ack] at hb4
  rw [has_urg] at hb5
  obtain rfl := ok_inj hb3
  obtain rfl := ok_inj hb4
  obtain rfl := ok_inj hb5
  have hsat' : sat = core.num.U64.saturating_add c.recv.next 1#u64 := by
    simp only [lift] at hsat; exact (ok_inj hsat).symm
  subst hsat' hPv
  have hW' : conn.Conn.receive_window iR iM eR eM c = ok W := hW
  have hcond := cond_false_of _ _ _ _ _ _ _ _ hpass.1 (hpass.2 L W isAcc ls hL hW' hacc hls)
  split at h
  next hc => exact absurd hc (Bool.eq_false_iff.mp hcond)
  obtain ⟨⟨c1', sh⟩, hsy, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  rw [ite_f hsyn] at hsy
  have e1 := Prod.mk.inj (ok_inj hsy)
  have hc1 : c1' = c := e1.1.symm
  obtain rfl : sh = false := e1.2.symm
  rw [hc1] at h
  try rw [ite_f (rfl : false = false)] at h
  obtain ⟨⟨step, c2'⟩, hstep, h⟩ := bind_ok_inv h
  rw [hgo] at hstep
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (ok_inj hstep)
  subst hs1 hs2
  simp only [uncurry_apply_pair] at h
  obtain ⟨b6, hb6, h⟩ := bind_ok_inv h
  obtain rfl := ok_inj hb6
  try rw [ite_t (rfl : true = true)] at h
  obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
  obtain ⟨c4, hc4, h⟩ := bind_ok_inv h
  obtain ⟨⟨e0, b7⟩, he0, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hb7⟩ := ecn_match_eq c4 e0 b7 he0
  simp only [uncurry_apply_pair] at h
  obtain ⟨b8, hb8, h⟩ := bind_ok_inv h
  rw [has_cwr] at hb8
  obtain rfl := ok_inj hb8
  obtain ⟨es, hes, h⟩ := bind_ok_inv h
  obtain ⟨b9, hb9, h⟩ := bind_ok_inv h
  obtain ⟨c5, hc5, h⟩ := bind_ok_inv h
  obtain ⟨c6, hc6, h⟩ := bind_ok_inv h
  obtain ⟨c7, hc7, h⟩ := bind_ok_inv h
  have hb7' : b7 = ecnB c4.agreed.ecn := ecn_bool_eq hb7
  have hb9' : b9 = ecnB c4.agreed.ecn := by
    cases hx : c4.agreed.ecn <;> simp only [hx] at hb9 <;> exact (ok_inj hb9).symm
  have hes' : es = tailEcn c4 sg := by
    rw [hb7'] at hes
    unfold tailEcn
    cases hc : (ecnB c4.agreed.ecn && (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr)
    · rw [ite_f hc] at hes; exact (ok_inj hes).symm
    · rw [ite_t hc] at hes; exact (ok_inj hes).symm
  subst hes'
  refine ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW', hacc, hc3, fun hA hS => ?_, fun hA => ?_,
    fun hce he => ?_, fun hce => ?_, hc6, fun hA => ?_⟩
  · rw [ite_t hA] at hc4
    obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
    obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
    simp only [uncurry_apply_pair] at hc4
    change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
      arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
    rw [hS] at hc4
    exact hc4
  · cases hI : isAcc
    · rw [hI] at hc4; exact (ok_inj hc4).symm
    · have hS := hA hI
      rw [ite_t hI] at hc4
      obtain ⟨⟨s1, b10⟩, hsb, hc4⟩ := bind_ok_inv hc4
      obtain ⟨rfl, rfl⟩ := stamps_match_eq c3 s1 b10 hsb
      simp only [uncurry_apply_pair] at hc4
      change (if (match c3.agreed.stamps with | .On => true | .Off => false) = true then
        arrive.Conn.note_timestamp iR iM eR eM c3 sg else ok c3) = ok c4 at hc4
      rw [hS] at hc4
      exact (ok_inj hc4).symm
  · rw [hb9', ite_t (show (ce && ecnB c4.agreed.ecn) = true by rw [hce, he]; rfl)] at hc5
    exact hc5
  · have hoff : (ce && ecnB c4.agreed.ecn) = false := by
      cases hce' : ce
      · rfl
      · rw [hce hce']; rfl
    rw [hb9', ite_f hoff] at hc5
    exact (ok_inj hc5).symm
  · rw [ite_t hA] at hc7
    obtain rfl := ok_inj hc7
    obtain ⟨⟨s1, b10⟩, hs1, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    obtain ⟨rfl, hb10⟩ := state_match_eq c6 s1 b10 hs1
    cases hb : b10
    · rw [hb] at hb10 h
      try rw [ite_f (rfl : false = false)] at h
      have hncl : c6.state ≠ .Closed := fun hh => Bool.false_ne_true (hb10.mpr hh)
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      obtain ⟨⟨f, b11⟩, hf, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨r, b12⟩, hrr, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ka, b13⟩, hka, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      obtain ⟨rfl, hb11⟩ := fin_match_eq c6 f b11 hf
      obtain ⟨rfl, hb12⟩ := resend_match_eq c6 r b12 hrr
      obtain ⟨rfl, hb13⟩ := ka_match_eq c6 ka b13 hka
      have hcnd : ((((((c6.ack_owed || decide (i1 > 0#u64)) || decide ¬ b11 = true) ||
          decide ¬ b12 = true) || b13) || decide (c6.send.next = c6.send.iss))) = tailOwes c6 i1 := by
        rw [hb11, hb12, hb13]; unfold tailOwes
        cases c6.send.fin <;> cases c6.resend <;> cases c6.keep_alive_owed <;> simp
      refine ⟨?_, fun hc => absurd hc hncl, fun _ => ⟨i1, hi1, ?_⟩⟩
      · split at h <;> exact (Prod.mk.inj (ok_inj h)).1.symm
      · split at h
        next hc =>
          rw [hcnd] at hc
          rw [hc, Bool.or_true]
          exact (Prod.mk.inj (ok_inj h)).2.symm
        next hc =>
          rw [hcnd] at hc
          rw [Bool.eq_false_iff.mpr hc, Bool.or_false]
          exact (Prod.mk.inj (ok_inj h)).2.symm
    · rw [hb] at hb10 h
      try rw [ite_t (rfl : true = true)] at h
      have hcl : c6.state = .Closed := hb10.mp rfl
      have e := Prod.mk.inj (ok_inj h)
      exact ⟨e.1.symm, fun _ => e.2.symm, fun hn => absurd hcl hn⟩

end GoTail

end TcpLayerTopDataGeneralGo
