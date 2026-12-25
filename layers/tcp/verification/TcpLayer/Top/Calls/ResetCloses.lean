import TcpLayer.Top.Calls.LeftAlone
import TcpLayer.Top.Calls.NameOver
import TcpLayer.Top.Calls.NotRebuilt
import TcpLayer.Top.Calls.ResetOver
import TcpLayer.Top.Calls.DialNow
import TcpLayer.Top.Join.HoldersSteps
import TcpLayer.Top.Join.ProjectCrossed
import TcpLayer.Top.Join.RecordEveryReading
import TcpLayer.Top.Join.SegmentCrossed

/-! # The call that takes the reset for a SYN closes the connection of the OPEN

`reset_closes`: TCP is given a reset that acknowledges the SYN of an active OPEN, the first segment that comes between
the two sockets. No row that has the name of the OPEN is open after the call. TCP never leaves such a segment alone
(`control_of_reset`): a reset for a connection it holds owes no reply. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpProtoSpec.Lookup TcpLayerTopInv TcpLayerTopJoin
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s' : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A reset that TCP may leave alone is for no pair that it holds. -/
theorem control_of_reset {src dst : Address} {x : SegmentIn}
    (control : (tcpForm config key cookieKey deviceMtu).controlOnly l (.host (.segment src dst x)))
    (rst : (parseHeader x.bytes).flags.rst = true) :
    ∃ cs, HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
        (toHostLog (project l)) cs (tcpCookieTags cookieKey) ∧
      arrivedFor src dst x.bytes ∉ (held cs (toHostLog (project l))).tcbs := by
  have header {a : Arriving} (is : a.s = x) (accepted : a.Accepted) : a.seg.header = parseHeader x.bytes := by
    obtain ⟨_, _, _, _, _, _, _, header, -⟩ := accepted
    rw [← is]; exact header
  obtain ⟨cs, reads, ⟨free, -⟩ | (⟨no, -⟩ | needs) | ⟨no, -⟩⟩ := control
  · exact ⟨cs, reads, fun held_ => free _ held_ ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact (Bool.false_ne_true (no.symm.trans rst)).elim
  · rcases needs with ⟨_, _, _, -, accepted, -, no, -⟩ | ⟨_, _, _, _, -, accepted, -, no, -⟩ <;>
      exact (Bool.false_ne_true (no.symm.trans ((congrArg (·.flags.rst) (header rfl accepted)).trans rst))).elim
  · exact (Bool.false_ne_true (no.symm.trans rst)).elim

theorem reset_closes (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {now : U64} {b a}
    (evidence : tcpArrivalEvidence deviceMtu b) (run : (tcpTakes mem).arrive s now b = ok (a, s'))
    {nm : TcpName} {pair : Option (Lookup.Pair Address)} {t : Nat} {here : Address} {port : UInt16}
    {remote : Lookup.Socket Address} {c : Bool} {route : Option (List Nat)}
    (opened : .conn (tcpNameId nm) ⟨pair, some (.active port remote),
      .entry (.user t (.openActive (some here) c route))⟩ ∈ toHostLog (project l))
    (unheard : ∀ x ∈ subLog (tcpNameId nm) (toHostLog (project l)), ∀ r m, x.ev ≠ .entry (.received r m))
    {src dst : Address} {x : SegmentIn}
    (reads : ∀ done, tcpReadingWithSettle.below done (.record b) = .host (.segment src dst x))
    (pairIs : arrivedFor src dst x.bytes = ⟨⟨here, port⟩, remote⟩)
    {net : Network} (over : network (arrivedFor src dst x.bytes) = some net) {seg : Segment}
    (accept : Received net x.bytes (.accept seg)) (plain : optionArea x.bytes = [])
    (enters : ∀ a : Arrival, a.segment.header = parseHeader x.bytes →
      a.broadcastDestination = x.facts.broadcastDestination → a.sourceValid = x.facts.sourceValid →
      discardsIngress a = false)
    {y : Tagged Msg} {tx : Tx} {more : SendMore} (went : y ∈ subLog (tcpNameId nm) (toHostLog (project l)))
    (sent : y.ev = .entry (.sent tx more)) (syn : tx.seg.header.flags.syn = true)
    (rst : (parseHeader x.bytes).flags.rst = true) (ack : (parseHeader x.bytes).flags.ack = true)
    (noSyn : (parseHeader x.bytes).flags.syn = false) (acks : (parseHeader x.bytes).ack = tx.seg.header.seq + 1) :
    NameClosed mem s' nm := by
  obtain ⟨i, at_⟩ := List.mem_iff_getElem?.mp opened
  have early := (List.getElem?_eq_some_iff.mp at_).1
  obtain ⟨_, ran, ⟨es, rel', -⟩ | ⟨-, control, -⟩⟩ := taken_or_left_alone now b rel evidence
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans run)
    have took : (project es).flatMap CallsEv.below = [.host (.segment src dst x)] := by
      have before := rel.1.below
      have after := rel'.1.below
      rw [List.flatMap_append, before, tookBelow_append] at after
      rw [← base_below (config := config) (deviceMtu := deviceMtu) (key := key) (cookieKey := cookieKey),
        List.append_cancel_left after]
      simp [tookBelow, reads]
    obtain ⟨k, e, place, inside, first⟩ := first_segment took
    have joined : toHostLog (project (l ++ es)) = toHostLog (project l) ++ toHostLog (project es) := by
      rw [project_append, toHostLog_append]
    have place : (toHostLog (project (l ++ es)))[(toHostLog (project l)).length + k]? = some e := by
      rw [joined, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left, place]
    have at_ := (show (toHostLog (project (l ++ es)))[i]? = _ by
      rw [joined, List.getElem?_append_left early]).trans at_
    have cut : (toHostLog (project (l ++ es))).take ((toHostLog (project l)).length + k) =
        toHostLog (project l) ++ (toHostLog (project es)).take k := by
      rw [joined, List.take_length_add_append]
    obtain ⟨cs, z, own, rows, last, now_⟩ := dial_last rel' (List.mem_of_getElem? at_)
    have named := mem_names_of_conn_mem (List.mem_of_getElem? at_)
    have openFirst := let ⟨_, _, base, _⟩ := rel'; base.open_first (tcpNameId nm)
    have current_ : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project (l ++ es)))).length =
        some (z, z.log) := by
      rw [← Uniq.current_last _ _ last, ← (own.1 _ named).ownEvents, List.length_map]
    refine .of_reading rel' own current_ ?_
    rcases now_ with ended_ | opens
    · exact ended_
    refine reset_over own openFirst (rows.listen_start_clean _ named) at_
      (fun w inRecord => not_rebuilt rel' (List.mem_of_getElem? at_) (mem_of_mem_subLog inRecord)) last
      (fun quiet => quiet_log quiet.1 quiet.2 opens) (Nat.lt_add_right k early) place (fun w inRecord r m is => ?_)
      inside pairIs over accept plain enters (y := y) (by
        rw [cut, TcpLayerTopRecoverable.subLog_append]; exact List.mem_append_left _ went) sent syn rst ack noSyn acks
    rw [cut, TcpLayerTopRecoverable.subLog_append] at inRecord
    rcases List.mem_append.mp inRecord with old | new
    · exact unheard w old r m is
    have new := mem_of_mem_subLog new
    have inLog : .conn (tcpNameId nm) w ∈ toHostLog (project (l ++ es)) :=
      joined ▸ List.mem_append_right _ (List.mem_of_mem_take new)
    obtain ⟨n, place⟩ := List.mem_iff_getElem?.mp (TcpLayerCookie.mem_subLog_of_conn_mem' inLog)
    obtain ⟨d, -, -, addressed, -⟩ := (own.1 _ named).tagAt place
    refine first _ new d.pair.remoteSocket.address d.pair.localSocket.address (r.input m) ?_
    simp [HostEv.below, Tagged.below, is, TcpProtoSpec.Ev.below, addressed (by rw [is]; rfl)]
  · refine (NameKept.of_holders (.of_arrive laws run)).closed ?_
    obtain ⟨cs, z, own, rows, last, now_⟩ := dial_last rel opened
    have named := mem_names_of_conn_mem opened
    have current_ : current (cs (tcpNameId nm)) (subLog (tcpNameId nm) (toHostLog (project l))).length =
        some (z, z.log) := by
      rw [← Uniq.current_last _ _ last, ← (own.1 _ named).ownEvents, List.length_map]
    refine .of_reading rel own current_ ?_
    by_contra going
    have opens := now_.resolve_left going
    rw [reads] at control
    obtain ⟨ds, others, free⟩ := control_of_reset control rst
    obtain ⟨-, _, base, -⟩ := rel
    have holds := (held_since_open own (base.open_first _) (rows.listen_start_clean _ named) at_ last
      (Bool.eq_false_iff.mpr going) (fun quiet => quiet_log quiet.1 quiet.2 opens) early).2
    rw [List.take_length, ← recordAt_same_reading base.toRel own rows others named] at holds
    exact free (List.mem_flatMap.mpr ⟨_, named, by rw [holds, pairIs]; exact List.mem_singleton_self _⟩)

#print axioms reset_closes

end TcpTop
