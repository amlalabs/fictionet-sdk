import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.TellsTcpIoCore
import StackProofs.Top.Glue.PollTcpLookCases

/-! # `TellsCall`: `readable`, `peek` and `peek_slice`

What the three calls told their caller is true of the records, whatever they answered.

Without an open premise: `Ok`, `Err .InvalidHandle` and `Err .WouldBlock`. For every other `Err` a premise stands
that is an OPEN FACT, not proved of a run: `holds` (`HoldsItsRow`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_streams.tcp (TcpName)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {m : PublicModel p} {n : Nat}
  {s : Settings} {g : Program} {r : Records}

/-- The look was refused: the handle is unknown, opened no connection, or its connection gives no more octets. -/
private theorem receiveRefused_of_looked (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {e : sockets.tcp.RecvError}
    (holds : e ≠ .InvalidHandle → e ≠ .WouldBlock → HoldsItsRow before.sockets handle)
    (looked : TcpLooked p.tcp before.sockets.tcp handle (.refused e)) :
    ReceiveRefused codeOffsets s r g handle none e := by
  cases looked with
  | unknown row => exact .handle fun held => stands.program.tcp_not_refused held row
  | unnamed row name => exact .never (recv_name_says stands.program minted row name)
  | over row name runs empty asked =>
    have has := recv_name_says stands.program minted row name
    have rel := tcpRel_of_reached stands.reached stands.records base
    have none_ := TcpTop.readable_second_nil_of_first_nil rel runs empty
    have owns known ends := (holds known ends).owns stands.program minted row has
    unfold sockets.tcp_data.TcpSockets.recv_empty at asked
    obtain ⟨listens, heard, asked⟩ := Library.bind_ok_inv asked
    cases listens with
    | true =>
      obtain rfl := core.result.Result.Err.inj (Library.ok_inj asked)
      exact receiveRefused_of_listen stands.reached stands.records base has (owns nofun nofun) runs heard none
    | false =>
      obtain ⟨refusal, read, asked⟩ := Library.bind_ok_inv asked
      cases refusal with
      | none => cases Library.ok_inj asked
      | some why =>
        obtain ⟨_, mapped, asked⟩ := Library.bind_ok_inv asked
        obtain rfl := core.result.Result.Err.inj (Library.ok_inj asked)
        exact receiveRefused_of_read_refusal stands.reached stands.records base has
          (owns (recv_error_ends mapped).1 (recv_error_ends mapped).2) runs ⟨empty, none_⟩ read mapped none

/-- The look found no octet, and more may come. -/
private theorem noneYet_of_looked (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64)
    (looked : TcpLooked p.tcp before.sockets.tcp handle .nothing) :
    ∃ nm, g.nm handle = some nm ∧ NoneYet codeOffsets s r g handle nm := by
  cases looked with
  | @nothing _ nm _ _ row name runs empty asked =>
    have has : g.nm handle = some nm := recv_name_says stands.program minted row name
    have rel := tcpRel_of_reached stands.reached stands.records base
    have none_ := TcpTop.readable_second_nil_of_first_nil rel runs empty
    unfold sockets.tcp_data.TcpSockets.recv_empty at asked
    obtain ⟨listens, -, asked⟩ := Library.bind_ok_inv asked
    cases listens with
    | true => cases Library.ok_inj asked
    | false =>
      obtain ⟨refusal, read, asked⟩ := Library.bind_ok_inv asked
      cases refusal with
      | none =>
        exact ⟨nm, has, noneYet_of_read_refusal_none stands.reached stands.records base stands.program has runs
          ⟨empty, none_⟩ read⟩
      | some _ =>
        obtain ⟨_, -, asked⟩ := Library.bind_ok_inv asked
        cases Library.ok_inj asked

/-- The caller was shown the first of the unread octets, and none only if it asked for none. -/
private theorem tellsTcp_shown_octets (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) {first second : Slice U8} {octets : List U8}
    {most : Nat} (looked : TcpLooked p.tcp before.sockets.tcp handle (.octets first second))
    (front : octets <+: first.val ++ second.val) (fits : octets.length ≤ most)
    (asked : first.val ≠ [] → octets = [] → most = 0) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most (.Ok octets)) := by
  cases looked with
  | @octets _ nm _ _ row name runs some_ =>
    have has : g.nm handle = some nm := recv_name_says stands.program minted row name
    have owns := TcpTop.readable_nonempty_owns (tcpRel_of_reached stands.reached stands.records base) runs some_
    refine ⟨_, rfl, fits, nm, has,
      agree_with_shown stands.reached stands.records base stands.program has owns runs front, ?_, rfl⟩
    split
    next nil => exact .inl (asked some_ nil)
    next shown => exact receivable_of_readable stands.reached stands.records base runs front shown

/-- The caller was shown no octet: none is there yet. -/
private theorem tellsTcp_shown_nothing (stands : StandsWith codeOffsets s n before m g r) (base : BaseAsAsked s m)
    {handle : sockets.TcpHandle} (minted : handle.tag ≠ 0#u64) (most : Nat)
    (looked : TcpLooked p.tcp before.sockets.tcp handle .nothing) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most (.Ok [])) := by
  obtain ⟨nm, has, yet⟩ := noneYet_of_looked stands base minted looked
  exact ⟨_, rfl, Nat.zero_le _, nm, has, .inl List.nil_prefix, by rw [ite_eq_left rfl]; exact .inr yet, rfl⟩

/-- The caller was refused. -/
private theorem tellsTcp_shown_refused {handle : sockets.TcpHandle} {e : sockets.tcp.RecvError}
    (why : ReceiveRefused codeOffsets s r g handle none e) (most : Nat) (step : Step) :
    ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most (.Err e)) :=
  ⟨g, fun _ no => absurd no List.not_mem_nil, rfl, why⟩

/-- A look at the unread octets, from what it showed. -/
private theorem tellsCall_shown {call : PublicCall p before before} {handle : sockets.TcpHandle} {most : Nat}
    {answer : core.result.Result (List U8) sockets.tcp.RecvError} (free : call.layerFree = true)
    (shows : shownBy call = .tcpShown handle most answer)
    (tells : ∀ {n : Nat} {m : PublicModel p} {g : Program} {r : Records} (step : Step),
      StandsWith codeOffsets s n before m g r → BaseAsAsked s m →
      ∃ told, TellsTcp codeOffsets s r step [] g told (.tcpShown handle most answer)) :
    TellsCall codeOffsets s call := by
  refine tellsCall_quiet (fun saw => (saw.of_free free).1) (fun _ => by rw [shows]; trivial) fun step stands base => ?_
  obtain ⟨told, onTcp⟩ := tells step stands base
  rw [shows, Records.and_nothing]
  exact ⟨told, onTcp, ⟨rfl, rfl⟩, nofun⟩

theorem tellsCall_tcpReadable (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.readable p.tcp before.sockets.tcp handle = ok answer)
    (holds : ∀ e, answer = .Err e → e ≠ .InvalidHandle → e ≠ .WouldBlock → HoldsItsRow before.sockets handle) :
    TellsCall codeOffsets s (PublicCall.tcpReadable (p := p) (before := before) handle minted answer ran) := by
  refine tellsCall_shown rfl rfl fun step stands base => ?_
  rcases tcp_readable_cases ran with ⟨e, rfl, looked⟩ | ⟨rfl, looked⟩ | ⟨first, second, rfl, looked⟩
  · exact tellsTcp_shown_refused (receiveRefused_of_looked stands base minted (holds e rfl) looked) _ step
  · obtain ⟨nm, has, yet⟩ := noneYet_of_looked stands base minted looked
    exact tellsTcp_shown_refused (.none_ nm has yet) _ step
  · exact tellsTcp_shown_octets stands base minted looked (List.prefix_append _ _) first.property
      (fun some_ nil => absurd nil some_) step

theorem tellsCall_tcpPeek (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (most : Usize)
    (answer : core.result.Result (Slice U8) sockets.tcp.RecvError)
    (ran : sockets.tcp_data.TcpSockets.peek p.tcp before.sockets.tcp handle most = ok answer)
    (holds : ∀ e, answer = .Err e → e ≠ .InvalidHandle → e ≠ .WouldBlock → HoldsItsRow before.sockets handle) :
    TellsCall codeOffsets s (PublicCall.tcpPeek (p := p) (before := before) handle minted most answer ran) := by
  refine tellsCall_shown rfl rfl fun step stands base => ?_
  rcases tcp_peek_cases ran with ⟨e, rfl, looked⟩ | ⟨lent, rfl, ⟨nil, looked⟩ | ⟨first, second, is, looked⟩⟩
  · exact tellsTcp_shown_refused (receiveRefused_of_looked stands base minted (holds e rfl) looked) _ step
  · rw [octetsLent, nil]
    exact tellsTcp_shown_nothing stands base minted _ looked step
  · rw [octetsLent, is]
    exact tellsTcp_shown_octets stands base minted looked ((List.take_prefix _ _).trans (List.prefix_append _ _))
      (List.length_take_le _ _) (fun some_ nil => (List.take_eq_nil_iff.mp nil).resolve_right some_) step

theorem tellsCall_tcpPeekSlice (handle : sockets.TcpHandle) (minted : handle.tag ≠ 0#u64) (out : Slice U8)
    (answer : core.result.Result Usize sockets.tcp.RecvError) (filled : Slice U8)
    (ran : sockets.tcp_data.TcpSockets.peek_slice p.tcp before.sockets.tcp handle out = ok (answer, filled))
    (holds : ∀ e, answer = .Err e → e ≠ .InvalidHandle → e ≠ .WouldBlock → HoldsItsRow before.sockets handle) :
    TellsCall codeOffsets s
      (PublicCall.tcpPeekSlice (p := p) (before := before) handle minted out answer filled ran) := by
  refine tellsCall_shown rfl rfl fun step stands base => ?_
  rcases tcp_peek_slice_cases ran with ⟨e, rfl, looked⟩ | ⟨count, rfl, ⟨rfl, looked⟩ | ⟨first, second, is, looked⟩⟩
  · exact tellsTcp_shown_refused (receiveRefused_of_looked stands base minted (holds e rfl) looked) _ step
  · have none_ : filled.val.take (0#usize).val = [] := by simp
    rw [octetsRead, none_]
    exact tellsTcp_shown_nothing stands base minted _ looked step
  · rw [octetsRead, is]
    exact tellsTcp_shown_octets stands base minted looked (List.take_prefix _ _) (List.length_take_le _ _)
      (fun some_ nil => (List.take_eq_nil_iff.mp nil).resolve_right fun both =>
        some_ (List.append_eq_nil_iff.mp both).1) step

#print axioms tellsCall_tcpReadable
#print axioms tellsCall_tcpPeek
#print axioms tellsCall_tcpPeekSlice

end StackAccept
