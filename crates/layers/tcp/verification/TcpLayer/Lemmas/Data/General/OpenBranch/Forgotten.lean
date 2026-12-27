import TcpLayer.Effect.Arrive.TextForgotten
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull

/-! An acknowledgment processed to the end answers every keep-alive: the row it leaves has none
outstanding (`last_keep_alive`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

open TcpLayerTopDataGeneralOpenBranch (ChecksPass)
open TcpLayerTopDataGeneralRxBridge (SegRel)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem heard_forgets {row next : conn.Conn B E} {now : U64}
    (run : alive.Conn.heard iR iM eR eM row now = ok next) :
    next.incarnation.last_keep_alive = seq.FAR := by
  cases (TcpLayerHeard.heard_effect iR iM eR eM row now next).mp run with
  | on _ arm =>
    rw [TcpEffect.arm_idle_eq] at arm
    obtain rfl := Library.ok_inj arm
    rfl
  | off => rfl

private theorem synAck_forgotten {row entered : conn.Conn B E} {sg : arrive.Seg} {syn : Bool}
    (run : TcpEffect.GoSynAckEcn iR iM eR eM row sg syn entered) :
    TcpEffect.StaysForgotten row entered := by
  cases syn with
  | true =>
    obtain ⟨settled, settle, refresh⟩ := run
    have refreshed := TcpEffect.refresh_cold_mask_forgotten refresh
    obtain ⟨_, _, -, -, rfl⟩ := (TcpEffect.syn_ack_ecn_effect iR iM eR eM row sg settled).mp settle
    exact fun far => refreshed far
  | false => exact .of_eq (congrArg (·.incarnation.last_keep_alive) (run : entered = row))

/-- The run of `arrive_open_general_with` on an acknowledgment without RST that the checks let
through and `arrive_ack_with` let go on. -/
theorem go_forgets_past {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : TcpProtoSpec.Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hack : s.header.flags.ack = true)
    (passed : ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c'.last_keep_alive = seq.FAR := by
  obtain ⟨_, _, isAcc, c3, c4, c5, entered, c6, -, -, -, heard, noted, unnoted, marked, unmarked,
      synAck, text, live, closed, -⟩ :=
    go_tail_rows iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun
      (by rw [← hseg.flags]; exact hrst) passed (by rw [← hseg.flags]; exact hack) hgo
  have far3 := heard_forgets heard
  have far4 : c4.incarnation.last_keep_alive = seq.FAR := by
    by_cases on : isAcc = true ∧ c3.agreed.stamps = .On
    · cases (TcpEffect.note_timestamp_effect iR iM eR eM c3 sg c4).mp (noted on.1 on.2) <;> exact far3
    · rw [unnoted fun accepted => by
        cases stamps : c3.agreed.stamps
        · rfl
        · exact absurd ⟨accepted, stamps⟩ on]
      exact far3
  have far5 : c5.incarnation.last_keep_alive = seq.FAR := by
    by_cases on : isAcc = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · have kept := TcpEffect.refresh_cold_mask_forgotten (marked on.1 on.2.1 on.2.2)
      exact kept far4
    · rw [unmarked fun accepted mark => by
        cases ecn : c4.agreed.ecn
        · rfl
        · exact absurd ⟨accepted, mark, ecn⟩ on]
      exact far4
  have farEntered : entered.incarnation.last_keep_alive = seq.FAR := by
    have kept := synAck_forgotten synAck
    exact kept far5
  have far6 := TcpEffect.arrive_text_forgotten text farEntered
  by_cases ended : c6.state = .Closed
  · rw [(closed ended).2]; exact far6
  · rw [(live ended).2.1]; exact far6

/-- The run of `arrive_open_general_with` on an accepted acknowledgment without SYN or RST that
`arrive_ack_with` let go on. -/
theorem go_forgets_keep_alive {c c2 c' : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : TcpProtoSpec.Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hpass : ChecksPass iR iM eR eM c sg)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c')) :
    c'.last_keep_alive = seq.FAR :=
  go_forgets_past hseg hrst hack (fun r checks =>
    ⟨TcpLayerTopDataGeneralOpenBranch.checks_accepted checks hpass,
      TcpEffect.OpenReads.synEnds_of_no_syn c
        ((TcpLayerTopDataGeneralOpenBranch.checks_syn checks).trans
          (by rw [← hseg.flags]; exact hsyn))⟩) hgo hrun

#print axioms go_forgets_past
#print axioms go_forgets_keep_alive

end TcpLayerTopDataGeneralGo
