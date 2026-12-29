import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpLookCases

/-! # `TellsCall`: `readable`, `peek` and `peek_slice`

What the three calls told their caller is true of the records, whatever they answered. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- The look was refused: the handle is unknown, opened no connection, or its connection gives no more octets. -/
private theorem receiveRefused_of_looked (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {e : sockets.tcp.RecvError}
    (looked : TcpLooked p.tcp before.sockets.tcp handle (.refused e)) :
    ReceiveRefused codeOffsets s r g handle none e := by
  cases looked with
  | unknown row => exact .handle fun held => stands.program.tcp_not_refused held row
  | unnamed row named => exact .never (recv_name_says stands.program minted row named)
  | over row named runs empty asked =>
    have none_ := TcpTop.readable_second_nil_of_first_nil
      (tcpRel_of_reached stands.reached stands.records stands.holds) runs empty
    exact receiveRefused_of_empty stands (recv_name_says stands.program minted row named) runs ⟨empty, none_⟩ asked

/-- The caller was shown the first of the unread octets, and none only if it asked for none. -/
private theorem tellsTcp_shown_octets (stands : StandsWith codeOffsets s n before m g r)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {first second : Slice U8} {octets : List U8}
    {most : Nat} (looked : TcpLooked p.tcp before.sockets.tcp handle (.octets first second))
    (front : octets <+: first.val ++ second.val) (fits : octets.length ≤ most)
    (asked : first.val ≠ [] → octets = [] → most = 0) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most (.Ok octets)) := by
  cases looked with
  | @octets _ nm _ _ row named runs some_ =>
    have has : g.nm handle = some nm := recv_name_says stands.program minted row named
    have owns := TcpTop.readable_nonempty_owns (tcpRel_of_reached stands.reached stands.records stands.holds) runs
      fun none_ => some_ (List.append_eq_nil_iff.mp none_).1
    refine ⟨_, rfl, fits, nm, has,
      agree_with_shown stands.reached stands.records stands.holds stands.program has owns runs front, ?_, rfl⟩
    split
    next nil => exact ⟨asked some_ nil, fun none_ => none_ _ some_
      (receivable_of_readable (tcpRel_of_reached stands.reached stands.records stands.holds) runs
        (List.prefix_append _ _) some_)⟩
    next shown => exact receivable_of_readable (tcpRel_of_reached stands.reached stands.records stands.holds) runs front shown

/-- The caller was refused. -/
private theorem tellsTcp_shown_refused {handle : sockets.TcpHandle} {e : sockets.tcp.RecvError}
    (why : ReceiveRefused codeOffsets s r g handle none e) (most : Nat) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most (.Err e)) :=
  ⟨g, fun _ no => absurd no List.not_mem_nil, rfl, why⟩

/-- A look at the unread octets, from what it showed. -/
private theorem tellsCall_shown {after : p.State} {call : PublicCall p before after} {handle : sockets.TcpHandle} {most : Nat}
    {answer : core.result.Result (List U8) sockets.tcp.RecvError} (free : call.layerFree = true)
    (shows : shownBy call = .tcpShown handle most answer)
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (step : Step),
      StandsWith codeOffsets s n before m g r →
      ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most answer)) :
    TellsCall codeOffsets s call := by
  refine tellsCall_quiet (fun saw => (saw.of_free free).1) (fun _ => by rw [shows]; trivial) fun step stands => ?_
  obtain ⟨told, onTcp⟩ := tells step stands
  rw [shows, Records.and_nothing]
  exact ⟨told, onTcp, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (most : Usize)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok answer) :
    TellsCall codeOffsets s (PublicCall.tcpPeek (p := p) (before := before) handle minted most answer ran) := by
  refine tellsCall_shown rfl rfl fun step stands => ?_
  rcases tcp_peek_cases ran with ⟨e, rfl, looked⟩ | ⟨lent, first, second, rfl, is, looked⟩
  · exact tellsTcp_shown_refused (receiveRefused_of_looked stands minted looked) _ step
  · rw [octetsLent, is]
    exact tellsTcp_shown_octets stands minted looked ((List.take_prefix _ _).trans (List.prefix_append _ _))
      (List.length_take_le _ _) (fun some_ nil => (List.take_eq_nil_iff.mp nil).resolve_right some_) step

theorem tellsCall_tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (next : p.TcpTable) (filled : Slice U8)
    (ran : sockets.calls.TcpCallsMutATcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, next, filled)) :
    TellsCall codeOffsets s
      (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer next filled ran) := by
  rw [StackEffect.tcp_view_peek_slice] at ran
  refine tellsCall_shown rfl rfl fun step stands => ?_
  rcases tcp_peek_slice_cases ran with ⟨e, rfl, looked⟩ | ⟨count, first, second, rfl, is, looked⟩
  · exact tellsTcp_shown_refused (receiveRefused_of_looked stands minted looked) _ step
  · rw [octetsRead, is]
    exact tellsTcp_shown_octets stands minted looked (List.take_prefix _ _) (List.length_take_le _ _)
      (fun some_ nil => (List.take_eq_nil_iff.mp nil).resolve_right fun both =>
        some_ (List.append_eq_nil_iff.mp both).1) step

#print axioms tellsCall_tcpPeek
#print axioms tellsCall_tcpPeekSlice

end StackAccept
