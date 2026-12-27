import StackProofs.Acceptance.ProgramCall
import StackProofs.Top.Accept.UdpHeadIs
import StackProofs.Top.Glue.PollPublicSocketObservationsUdpPeek
import StackProofs.Top.Glue.PollReturnsUdpReceive

/-! # What `peek`, `peek_options` and `peek_slice` show is of the first datagram of the socket's queue

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {handle : sockets.UdpHandle}
  {d : List U8 × sockets.udp.UdpTo}

private theorem udpPeekRead_head {table : p.UdpTable} {data : Slice U8} {peer : sockets.udp.UdpTo}
    (read : UdpPeekRead p.udp table handle (.Ok (data, peer))) : ∃ options, UdpHeadIs table handle (data.val, peer) options := by
  cases read with
  | datagram slot entry row m rest metas octets _ at_ held kind value =>
    obtain ⟨_, back, again, access⟩ := p.storage.udpLayer.rows.1 table.udp.rows slot
    cases Library.ok_inj (again.symm.trans at_.rowAt)
    exact ⟨_, slot, row, back, m, rest, metas, octets, ⟨at_.selected, at_.rowAt, access, held, kind⟩, Prod.ext value rfl, rfl⟩

theorem udpPeek_head (reached : PublicReached p before m)
    {answer : core.result.Result (Slice U8 × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.peek p.udp before.sockets.udp handle = ok answer)
    (shown : datagramLent answer = .Ok d) : ∃ options, UdpHeadIs before.sockets.udp handle d options := by
  cases answer with
  | Err _ => cases shown
  | Ok found =>
    cases shown
    exact udpPeekRead_head (.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran)

theorem udpPeekOptions_head (reached : PublicReached p before m)
    {answer : core.result.Result (Slice U8) sockets.udp.UdpRecvError} {shown : List U8}
    (ran : sockets.udp_calls.UdpSockets.peek_options p.udp before.sockets.udp handle = ok answer)
    (is : octetsLent answer = .Ok shown) :
    ∃ d options, UdpHeadIs before.sockets.udp handle d options ∧ shown = optionsFrom d.2 options := by
  cases UdpPeekOptionsRead.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | refused => cases is
  | datagram slot row back m rest metas octets _ found value =>
    cases is
    refine ⟨_, _, ⟨slot, row, back, m, rest, metas, octets, found, rfl, rfl⟩, ?_⟩
    rw [value]
    unfold optionsFrom isV6 udpReadPeer
    split <;> simp_all

theorem udpPeekSlice_head (reached : PublicReached p before m) {out filled : Slice U8}
    {answer : core.result.Result (Usize × sockets.udp.UdpTo) sockets.udp.UdpRecvError}
    (ran : sockets.udp_calls.UdpSockets.peek_slice p.udp before.sockets.udp handle out = ok (answer, filled))
    (shown : datagramRead answer filled = .Ok d) : ∃ options, UdpHeadIs before.sockets.udp handle d options := by
  cases UdpPeekSliceRead.of_run p.storage.udpEntries p.storage.udpLayer reached.udpQueuesRead ran with
  | refused | tooShort => cases shown
  | copied data peer count _ peek _ counted bytes =>
    cases shown
    rw [bytes, counted, List.take_left' rfl]
    exact udpPeekRead_head peek

#print axioms udpPeek_head
#print axioms udpPeekOptions_head
#print axioms udpPeekSlice_head

end StackAccept
