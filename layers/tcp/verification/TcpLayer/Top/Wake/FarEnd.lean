import TcpLayer.Top.Calls.SegmentOnRecord
import TcpLayer.Top.Join.ProjectCrossed
import TcpLayer.Top.Join.RecordPeer
import TcpLayer.Top.Join.SegmentCrossed
import TcpLayer.Top.Wake.PutOffConnection

/-! # Where the remote address of a connection that is put off comes from

RFC 9293 3.10.1: the remote socket is the one of the active OPEN, or it is "filled in by the parameters of the incoming SYN
segment". So the remote address of a connection that is put off is one that an active OPEN names, or the source of a
datagram that IP handed up, and that source is specified (`PutOffOnly.far_end`). -/

open Aeneas.Std (U8 U32 Usize)
open fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerAcceptance

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Aeneas.Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- A segment that TCP took is a datagram that IP handed up, from its source. -/
private theorem datagram_of_segment {src dst : Address} {x : SegmentIn} : ∀ {h done : List LayerEvSettle},
    .host (.segment src dst x) ∈ tookBelow tcpReadingWithSettle done h →
      ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧ tcpDgSource datagram.endpoints = src ∧
        x.facts.sourceUnspecified = unspecifiedSource src
  | [], _, took => nomatch took
  | e :: rest, _, took => by
    rcases List.mem_append.mp took with here | later
    · cases e with
      | below up =>
        cases up with
        | ProbeDue => cases List.mem_singleton.mp here
        | Upward up =>
          cases up with
          | Error => cases List.mem_singleton.mp here
          | Transport number datagram =>
            cases List.mem_singleton.mp here
            exact ⟨number, datagram, List.mem_cons_self, rfl, rfl⟩
      | unsent why => cases why <;> cases List.mem_singleton.mp here
      | _ => simp [tcpReadingWithSettle, tcpReading] at here
    · obtain ⟨number, datagram, inside, is⟩ := datagram_of_segment later
      exact ⟨number, datagram, List.mem_cons_of_mem _ inside, is⟩

/-- **The remote address of a connection that is put off** is one that an active OPEN on its record names, or the source of
a datagram that IP handed up, which is specified. -/
theorem PutOffOnly.far_end {Q : Bool → fictionet_proto_tcp.segment.Network → U8 → Prop}
    (all : PutOffOnly mem s.clock.val Q s) (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) {nm : Nat}
    (put : PutOff mem s nm)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {c : Inc Msg} {log : List (Ev Msg)}
    (now : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    (∃ x ∈ subLog nm (toHostLog (project l)), ∃ port t here b route,
      x.opens = some (.active port c.pair.remoteSocket) ∧ x.ev = .entry (.user t (.openActive here b route))) ∨
    ∃ number datagram, .below (.Upward (.Transport number datagram)) ∈ h ∧
      tcpDgSource datagram.endpoints = c.pair.remoteSocket.address ∧
      unspecifiedSource c.pair.remoteSocket.address = false := by
  obtain ⟨at_, i, row, slot, rfl, open_, marked⟩ := put
  obtain ⟨_, base, -⟩ := rel.2
  obtain ⟨_, own, rows, -⟩ := base.witness
  have connects := (all.row base.toRel (congrArg _ at_.symm) slot.choose_spec.2.2 marked).1
  have paired : HasFourTuple row.state := by cases state : row.state <;> trivial
  obtain ⟨inc, active, -⟩ := active_of_open rows.rows slot open_
  have named := active.in_names
  have holds := tcbsOf_row rel slot paired own active.latest
  have same : inc.pair = c.pair := (pair_of_tcbs holds).trans
    (pair_of_tcbs (tcbsOf_row rel slot paired reads (last_now reads named now).1)).symm
  refine (same ▸ far_end_named own named (base.toRel.opened.first _) (rows.rows.listen_start_clean _ named)
    (List.mem_of_getLast? active.latest) (holds ▸ List.cons_ne_nil _ _)).imp_right ?_
  rintro ⟨⟨_, _, _⟩, onRecord, r, m, rfl, rfl, specified⟩
  have crossed := segment_below.mpr ⟨_, Uniq.mem_subLog onRecord,
    List.mem_flatMap.mpr ⟨.segment (r.input m), List.mem_singleton_self _, List.mem_singleton_self _⟩⟩
  rw [← base_below, rel.1.below] at crossed
  obtain ⟨number, datagram, inside, source, facts⟩ := datagram_of_segment crossed
  exact ⟨number, datagram, inside, source, facts.symm.trans specified⟩

#print axioms PutOffOnly.far_end

end TcpTop
