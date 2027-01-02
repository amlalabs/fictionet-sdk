import StackProofs.Acceptance.OnMemory
import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.PollReceiveLoopQuiet
import StackProofs.Top.Glue.IpHeld
import StackProofs.Top.Glue.IpUp
import StackProofs.Top.Glue.Ingress
import LinkLayer.Top.Reading
import StackProofs.Effect.Stack.SyncLinkDue

/-! # The socket set as the upper layer of a delivery, and what a delivery keeps -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}

/-- The translated `Upper` instance on the typed `SocketSet`. -/
abbrev socketUpper
    (tcp : sockets.TcpMemory TM TE B Runs Rows Owed)
    (udp : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses) :
    Upper (sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :=
  sockets.SocketSet.Insts.Fictionet_stackUpper tcp udp

/-- Projection of the typed `SocketSet` to its two native transport layer states. -/
abbrev socketTransports
    (ss : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses) :
    StackDriven.Transports TM UM B Runs Rows Owed Meta Payload UdpRows Addresses :=
  ⟨ss.tcp.host, ss.udp.udp⟩

/-! ## Unconditional stack field preservation across `deliver_frame` -/

/-- `Stack.deliver_frame` keeps `last_now`, `turn`, `own_last` and `link.medium` for any `Upper`. -/
theorem deliver_frame_keeps_fields {U : Type} (upper : Upper U)
    {st st' : stackOn! lm im} {u u' : U} {frame : Slice U8}
    (run : Stack.deliver_frame lm.mem im.mem upper st u frame = ok (st', u')) :
    st'.last_now = st.last_now ∧ st'.turn = st.turn ∧ st'.own_last = st.own_last ∧ st'.link.medium = st.link.medium := by
  unfold Stack.deliver_frame at run
  obtain ⟨⟨a, l⟩, hlink, run⟩ := Library.bind_ok_inv run
  have hmed : l.medium = st.link.medium := (LinkLayerTop.Later.arrive hlink).medium
  obtain ⟨⟨st1, u1⟩, hstep, hsync⟩ := Library.bind_ok_inv run
  have h1 : st1.last_now = st.last_now ∧ st1.turn = st.turn ∧ st1.own_last = st.own_last ∧ st1.link.medium = st.link.medium := by
    cases a with
    | Done =>
      unfold Stack.link_took at hstep
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, rfl, hmed⟩
    | Up packet =>
      obtain ⟨⟨o, i, u2⟩, -, hstep⟩ := Library.bind_ok_inv hstep
      cases o with
      | none =>
        cases Library.ok_inj hstep
        exact ⟨rfl, rfl, rfl, hmed⟩
      | some why =>
        unfold Stack.ip_refused at hstep
        simp only [uncurry_apply_pair] at hstep
        obtain ⟨l', href, hstep⟩ := Library.bind_ok_inv hstep
        obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
        cases Library.ok_inj hstep
        exact ⟨rfl, rfl, rfl, (LinkLayerTop.Later.refused (now := st.last_now) (why := why) href).medium.trans hmed⟩
    | Held =>
      obtain ⟨_, -, hstep⟩ := Library.bind_ok_inv hstep
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, rfl, hmed⟩
    | Refused _ =>
      cases Library.ok_inj hstep
      exact ⟨rfl, rfl, rfl, hmed⟩
  obtain ⟨st2, hdue, hret⟩ := Library.bind_ok_inv hsync
  cases Library.ok_inj hret
  rw [StackEffect.sync_link_due_eq] at hdue
  split at hdue <;> (cases Library.ok_inj hdue; exact h1)

end StackGlue.Poll
