module

public import ByteStreamProofs.Lemmas.Buffers
public import ByteStream
public import ByteStreamProofs.Effect.Socket.ResultBind
public import ByteStreamProofs.Effect.Socket.WayClear
public import ByteStreamProofs.Effect.Socket.WayNew
public import ByteStreamProofs.Effect.Socket.StateNew
public import ByteStreamProofs.Effect.Socket.Room
public import ByteStreamProofs.Effect.Socket.ClearSend
public import ByteStreamProofs.Effect.Socket.Fail
public import ByteStreamProofs.Effect.Socket.Take
public import ByteStreamProofs.Effect.Socket.Control
public import ByteStreamProofs.Effect.Socket.Choose
public import ByteStreamProofs.Effect.Socket.Holds
public import ByteStreamProofs.Effect.Socket.Apply
public import ByteStreamProofs.Effect.Socket.Give
public import ByteStreamProofs.Effect.Socket.DriveAbort
public import ByteStreamProofs.Effect.Socket.SendOne
public import ByteStreamProofs.Effect.Socket.DriveSendLoop
public import ByteStreamProofs.Effect.Socket.DriveSend
public import ByteStreamProofs.Effect.Socket.ProbeRecvEnd
public import ByteStreamProofs.Effect.Socket.RecvOne
public import ByteStreamProofs.Effect.Socket.DriveRecvLoop
public import ByteStreamProofs.Effect.Socket.DriveRecv
public import ByteStreamProofs.Effect.Socket.DriveReset
public import ByteStreamProofs.Effect.Socket.StreamRefresh
public import ByteStreamProofs.Effect.Socket.StreamDrive
public import ByteStreamProofs.Effect.Socket.OctetsSlice

@[expose] public section

open Aeneas Aeneas.Std Result
open fictionet_core
open fictionet_interface_byte_stream fictionet_interface_byte_stream.socket
  fictionet_interface_byte_stream.buffers byte_stream.octets
open SocketEffect

set_option autoImplicit false

namespace SocketProofs

variable {B S M : Type} {N : Usize}

/-- Both directions of `State` hold valid bounded queues of owned ranges under
the same configured `Ownership.Limits`. -/
structure Storage (view : B → Slice U8) (limits : ByteStream.Ownership.Limits)
    (s : State B N) (send_xs recv_xs : List (Octets B)) : Prop where
  send_rep : BuffersProofs.Represents view s.send.buffers send_xs
  recv_rep : BuffersProofs.Represents view s.recv.buffers recv_xs
  send_lim : BuffersProofs.limits s.send.buffers = limits
  recv_lim : BuffersProofs.limits s.recv.buffers = limits

theorem Storage.of_same_buffers {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {send_xs recv_xs : List (Octets B)}
    (h : Storage view limits s send_xs recv_xs)
    (hs : s'.send.buffers = s.send.buffers) (hr : s'.recv.buffers = s.recv.buffers) :
    Storage view limits s' send_xs recv_xs :=
  { send_rep := hs ▸ h.send_rep
    recv_rep := hr ▸ h.recv_rep
    send_lim := hs ▸ h.send_lim
    recv_lim := hr ▸ h.recv_lim }

/-- Existential storage invariant independent of the particular queued ranges. -/
def HasStorage (view : B → Slice U8) (limits : ByteStream.Ownership.Limits)
    (s : State B N) : Prop :=
  ∃ send_xs recv_xs, Storage view limits s send_xs recv_xs

/-- Memory bounds satisfied by a single direction's queue. -/
structure DirectionBounds (view : B → Slice U8) (limits : ByteStream.Ownership.Limits)
    (xs : List (Octets B)) : Prop where
  slots : xs.length ≤ limits.slots
  visible : ByteStream.Ownership.visible (xs.map (BuffersProofs.footprint view)) ≤ limits.bytes
  pinned : ByteStream.Ownership.pinned (xs.map (BuffersProofs.footprint view)) ≤
    limits.slots * limits.backing

theorem way_clear_of_represents
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (way : Way B N) (xs : List (Octets B))
    (hrep : BuffersProofs.Represents view way.buffers xs) :
    ∃ buffers,
      Way.clear inst way = ok { way with buffers } ∧
      BuffersProofs.Represents view buffers [] ∧
      BuffersProofs.limits buffers = BuffersProofs.limits way.buffers := by
  suffices ∃ buffers,
      WayClears inst way (xs.length + 1) { way with buffers } ∧
      BuffersProofs.Represents view buffers [] ∧
      BuffersProofs.limits buffers = BuffersProofs.limits way.buffers by
    obtain ⟨buffers, hrun, hr, hl⟩ := this
    exact ⟨buffers, hrun.call, hr, hl⟩
  induction xs generalizing way with
  | nil =>
    exact ⟨way.buffers, .empty (BuffersProofs.pop_empty inst hrep), hrep, rfl⟩
  | cons x rest ih =>
    obtain ⟨b1, hpop, hrep1, hlim1⟩ := BuffersProofs.pop_spec inst hrep
    obtain ⟨bf, hrun, hrepf, hlimf⟩ := ih { way with buffers := b1 } hrep1
    exact ⟨bf, .item hpop hrun, hrepf, hlimf.trans hlim1⟩

theorem way_clear_eq_of_represents
    (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    {way w' : Way B N} {xs : List (Octets B)}
    (hrep : BuffersProofs.Represents view way.buffers xs)
    (hclr : Way.clear inst way = ok w') :
    w' = { way with buffers := w'.buffers } ∧
      BuffersProofs.Represents view w'.buffers [] ∧
      BuffersProofs.limits w'.buffers = BuffersProofs.limits way.buffers := by
  obtain ⟨buffers, hcall, hrep', hlim'⟩ := way_clear_of_represents inst view way xs hrep
  rw [hcall] at hclr
  have heq : { way with buffers } = w' := ok.injEq.mp hclr
  subst heq
  exact ⟨rfl, hrep', hlim'⟩

theorem storage_memory_bounds {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s : State B N} {send_xs recv_xs : List (Octets B)}
    (hst : Storage view limits s send_xs recv_xs) :
    DirectionBounds view limits send_xs ∧ DirectionBounds view limits recv_xs := by
  have hs := ByteStream.Ownership.memory (hst.send_lim ▸ hst.send_rep.fits)
  have hr := ByteStream.Ownership.memory (hst.recv_lim ▸ hst.recv_rep.fits)
  exact ⟨{ slots := by simpa [List.length_map] using hs.1, visible := hs.2.1, pinned := hs.2.2 },
    { slots := by simpa [List.length_map] using hr.1, visible := hr.2.1, pinned := hr.2.2 }⟩

theorem new_storage (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (capacity segment backing : Usize)
    (hvalid : (ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val).Valid) :
    ∃ s, State.new N inst capacity segment backing = ok (some s) ∧
      Storage view (ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val)
        s [] [] := by
  obtain ⟨res, hbuf, hspec⟩ := BuffersProofs.new_spec inst view capacity segment backing
  cases res with
  | none => exact absurd hvalid hspec
  | some b =>
    obtain ⟨hrep, hcapEq, hsegEq, hbakEq⟩ := hspec
    have hcapNe : capacity ≠ 0#usize := by
      intro hz; subst hz; have := hvalid.2.1; have := hvalid.2.2; simp at *; omega
    have hsegNe : segment ≠ 0#usize := by
      intro hz; subst hz; have := hvalid.2.1; simp at *
    have hnNe : N ≠ 0#usize := by
      intro hz; subst hz; have := hvalid.1; simp at *
    obtain ⟨s, hnew, hns⟩ := state_new_some inst capacity segment backing hcapNe hsegNe hnNe hbuf
    have hlim : BuffersProofs.limits b =
        ByteStream.Ownership.Limits.mk N.val capacity.val segment.val backing.val := by
      simp [BuffersProofs.limits, hcapEq, hsegEq, hbakEq]
    exact ⟨s, hnew, {
      send_rep := hns.send_way.buffers_eq.symm ▸ hrep
      recv_rep := hns.recv_way.buffers_eq.symm ▸ hrep
      send_lim := hns.send_way.buffers_eq.symm ▸ hlim
      recv_lim := hns.recv_way.buffers_eq.symm ▸ hlim
    }⟩

theorem fail_storage (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s s' : State B N} {cause : Failure}
    (hst : HasStorage view limits s)
    (hf : State.fail inst s cause = ok s') :
    HasStorage view limits s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases (state_fail_effect inst s cause s').mp hf with
  | closed _ => exact ⟨send_xs, recv_xs, h⟩
  | alreadyFailed _ _ _ hws hwr =>
    have ⟨_, hrepS, hlimS⟩ :=
      way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
    have ⟨_, hrepR, hlimR⟩ :=
      way_clear_eq_of_represents inst view (way := { s.recv with failed := true }) h.recv_rep hwr
    exact ⟨[], [], {
      send_rep := hrepS, recv_rep := hrepR
      send_lim := hlimS.trans h.send_lim, recv_lim := hlimR.trans h.recv_lim
    }⟩
  | recorded _ _ hws hwr =>
    have ⟨_, hrepS, hlimS⟩ :=
      way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
    have ⟨_, hrepR, hlimR⟩ :=
      way_clear_eq_of_represents inst view (way := { s.recv with failed := true }) h.recv_rep hwr
    exact ⟨[], [], {
      send_rep := hrepS, recv_rep := hrepR
      send_lim := hlimS.trans h.send_lim, recv_lim := hlimR.trans h.recv_lim
    }⟩

theorem take_storage (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N} {c : Command B}
    {r : core.result.Result Unit (Command B)}
    (hst : HasStorage view limits s)
    (ht : State.take inst s c = ok (r, s')) :
    HasStorage view limits s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases (state_take_effect inst s c r s').mp ht with
  | writeBlocked _ => exact ⟨send_xs, recv_xs, h⟩
  | writeAccepted _ hpush =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law h.send_rep _
    obtain ⟨hp0, hlim0, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    exact ⟨send_xs ++ [_], recv_xs, {
      send_rep := hspec0.1, recv_rep := h.recv_rep
      send_lim := hlim0.trans h.send_lim, recv_lim := h.recv_lim
    }⟩
  | writeRefused _ hpush =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law h.send_rep _
    obtain ⟨hp0, _, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    exact ⟨send_xs, recv_xs, h.of_same_buffers hspec0.2.1 rfl⟩
  | finishClosed _ => exact ⟨send_xs, recv_xs, h⟩
  | finishOpen _ => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | closeClosed _ => exact ⟨send_xs, recv_xs, h⟩
  | closeOpen _ => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | abortClosed _ => exact ⟨send_xs, recv_xs, h⟩
  | abortOpen _ hws hwr =>
    have ⟨_, hrepS, hlimS⟩ :=
      way_clear_eq_of_represents inst view (way := { s.send with failed := true }) h.send_rep hws
    have ⟨_, hrepR, hlimR⟩ :=
      way_clear_eq_of_represents inst view (way := { s.recv with failed := true }) h.recv_rep hwr
    exact ⟨[], [], {
      send_rep := hrepS, recv_rep := hrepR
      send_lim := hlimS.trans h.send_lim, recv_lim := hlimR.trans h.recv_lim
    }⟩

/-- Control commands (`FinishWrite`, `Close`, `Abort`) always succeed
regardless of send queue occupancy. -/
theorem control_total (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s : State B N}
    (hst : HasStorage view limits s) :
    (∃ s1, State.take inst s .FinishWrite = ok (.Ok (), s1)) ∧
    (∃ s2, State.take inst s .Close = ok (.Ok (), s2)) ∧
    (∃ s3, State.take inst s .Abort = ok (.Ok (), s3)) := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  refine ⟨?_, ?_, ?_⟩
  · cases hc : s.notices.closed
    · exact ⟨_, (state_take_effect inst s .FinishWrite (.Ok ()) _).mpr (.finishOpen hc)⟩
    · exact ⟨s, (state_take_effect inst s .FinishWrite (.Ok ()) s).mpr (.finishClosed hc)⟩
  · cases hc : s.notices.closed
    · exact ⟨_, (state_take_effect inst s .Close (.Ok ()) _).mpr (.closeOpen hc)⟩
    · exact ⟨s, (state_take_effect inst s .Close (.Ok ()) s).mpr (.closeClosed hc)⟩
  · cases hc : s.notices.closed
    · obtain ⟨bs, hws, _, _⟩ :=
        way_clear_of_represents inst view { s.send with failed := true } send_xs h.send_rep
      obtain ⟨br, hwr, _, _⟩ :=
        way_clear_of_represents inst view { s.recv with failed := true } recv_xs h.recv_rep
      exact ⟨_, (state_take_effect inst s .Abort (.Ok ()) _).mpr (.abortOpen hc hws hwr)⟩
    · exact ⟨s, (state_take_effect inst s .Abort (.Ok ()) s).mpr (.abortClosed hc)⟩

theorem control_storage (inst : core.convert.AsRef B (Slice U8)) (view : B → Slice U8)
    (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s : State B N}
    (hst : HasStorage view limits s) (c : Control) :
    ∃ s', State.control inst s c = ok s' ∧ HasStorage view limits s' := by
  have htot := control_total inst hst
  cases c with
  | FinishWrite =>
    obtain ⟨s', ht⟩ := htot.1
    exact ⟨s', state_control_eq inst s .FinishWrite ht, take_storage inst view law hst ht⟩
  | Close =>
    obtain ⟨s', ht⟩ := htot.2.1
    exact ⟨s', state_control_eq inst s .Close ht, take_storage inst view law hst ht⟩
  | Abort =>
    obtain ⟨s', ht⟩ := htot.2.2
    exact ⟨s', state_control_eq inst s .Abort ht, take_storage inst view law hst ht⟩

theorem give_storage (inst : core.convert.AsRef B (Slice U8)) {view : B → Slice U8}
    {limits : ByteStream.Ownership.Limits} {s s' : State B N} {ev : Option (Event B)}
    (hst : HasStorage view limits s)
    (hg : State.give inst s = ok (ev, s')) :
    HasStorage view limits s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  obtain ⟨g, _, hap⟩ := (state_give_effect inst s ev s').mp hg
  cases hap with
  | nothing => exact ⟨send_xs, recv_xs, h⟩
  | failure => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | finish => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | close hwr =>
    have ⟨_, hrepR, hlimR⟩ :=
      way_clear_eq_of_represents inst view (way := { s.recv with failed := true }) h.recv_rep hwr
    exact ⟨send_xs, [], {
      send_rep := h.send_rep, recv_rep := hrepR
      send_lim := h.send_lim, recv_lim := hlimR.trans h.recv_lim
    }⟩
  | dataNone hpop =>
    obtain ⟨b', hp', hrep', hlim'⟩ := BuffersProofs.pop_spec inst h.recv_rep
    rw [hp'] at hpop; simp only [ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨_, hb'⟩ := hpop; subst hb'
    exact ⟨send_xs, recv_xs.tail, {
      send_rep := h.send_rep, recv_rep := hrep'
      send_lim := h.send_lim, recv_lim := hlim'.trans h.recv_lim
    }⟩
  | dataSome hpop =>
    obtain ⟨b', hp', hrep', hlim'⟩ := BuffersProofs.pop_spec inst h.recv_rep
    rw [hp'] at hpop; simp only [ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨_, hb'⟩ := hpop; subst hb'
    exact ⟨send_xs, recv_xs.tail, {
      send_rep := h.send_rep, recv_rep := hrep'
      send_lim := h.send_lim, recv_lim := hlim'.trans h.recv_lim
    }⟩
  | recvEnd => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩

theorem drive_abort_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {moved : Bool}
    (hst : HasStorage view limits s)
    (hcall : State.drive_abort inst facade s tcp = ok (moved, s', tcp')) :
    HasStorage view limits s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases (state_drive_abort_effect inst facade s tcp moved s' tcp').mp hcall with
  | pending _ _ => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | idle _ => exact ⟨send_xs, recv_xs, h⟩

theorem send_one_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {out : StepOutcome}
    (hst : HasStorage view limits s)
    (hrun : SendOneRun inst facade s tcp out s' tcp') :
    HasStorage view limits s' := by
  obtain ⟨send_xs, recv_xs, h⟩ := hst
  cases hrun with
  | empty _ => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | oob _ _ _ hpop =>
    obtain ⟨b', hp', hrep', hlim'⟩ := BuffersProofs.pop_spec inst h.send_rep
    rw [hp'] at hpop; simp only [ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨_, hb'⟩ := hpop; subst hb'
    exact ⟨send_xs.tail, recv_xs, {
      send_rep := hrep', recv_rep := h.recv_rep
      send_lim := hlim'.trans h.send_lim, recv_lim := h.recv_lim
    }⟩
  | emptyTail _ _ _ _ hpop =>
    obtain ⟨b', hp', hrep', hlim'⟩ := BuffersProofs.pop_spec inst h.send_rep
    rw [hp'] at hpop; simp only [ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨_, hb'⟩ := hpop; subst hb'
    exact ⟨send_xs.tail, recv_xs, {
      send_rep := hrep', recv_rep := h.recv_rep
      send_lim := hlim'.trans h.send_lim, recv_lim := h.recv_lim
    }⟩
  | sentZero _ _ _ _ _ => exact ⟨send_xs, recv_xs, h⟩
  | sentFull _ _ _ _ _ _ _ hpop =>
    obtain ⟨b', hp', hrep', hlim'⟩ := BuffersProofs.pop_spec inst h.send_rep
    rw [hp'] at hpop; simp only [ok.injEq, Prod.mk.injEq] at hpop
    obtain ⟨_, hb'⟩ := hpop; subst hb'
    exact ⟨send_xs.tail, recv_xs, {
      send_rep := hrep', recv_rep := h.recv_rep
      send_lim := hlim'.trans h.send_lim, recv_lim := h.recv_lim
    }⟩
  | sentPartial _ _ _ _ _ _ _ _ => exact ⟨send_xs, recv_xs, h.of_same_buffers rfl rfl⟩
  | full _ _ _ _ _ => exact ⟨send_xs, recv_xs, h⟩
  | closed _ _ _ _ _ _ hf => exact fail_storage inst ⟨send_xs, recv_xs, h⟩ hf

theorem drive_send_loop_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {moved moved' : Bool} {rem : Usize}
    (hst : HasStorage view limits s)
    (hrun : DriveSendLoopRun inst facade s tcp moved rem s' tcp' moved') :
    HasStorage view limits s' := by
  induction hrun with
  | zero => exact hst
  | more _ hone _ _ ih =>
    exact ih (send_one_storage inst facade hst ((state_send_one_effect inst facade _ _ _ _ _).mp hone))
  | stopChanged _ hone =>
    exact send_one_storage inst facade hst ((state_send_one_effect inst facade _ _ _ _ _).mp hone)
  | stopIdle _ hone =>
    exact send_one_storage inst facade hst ((state_send_one_effect inst facade _ _ _ _ _).mp hone)

theorem drive_send_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {moved : Bool}
    (hst : HasStorage view limits s)
    (hcall : State.drive_send inst facade s tcp = ok (moved, s', tcp')) :
    HasStorage view limits s' := by
  cases (state_drive_send_effect inst facade s tcp moved s' tcp').mp hcall with
  | skipped _ => exact hst
  | closedSend _ hloop _ _ _ _ _ =>
    obtain ⟨sxs, rxs, h⟩ := drive_send_loop_storage inst facade hst hloop
    exact ⟨sxs, rxs, h.of_same_buffers rfl rfl⟩
  | openSend _ hloop _ _ =>
    exact drive_send_loop_storage inst facade hst hloop

theorem probe_recv_end_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp tcp' : S} {moved : Bool}
    (hst : HasStorage view limits s)
    (hcall : State.probe_recv_end inst facade s tcp = ok (moved, s', tcp')) :
    HasStorage view limits s' := by
  cases (state_probe_recv_end_effect inst facade s tcp moved s' tcp').mp hcall with
  | data _ | empty _ => exact hst
  | finished _ =>
    obtain ⟨sxs, rxs, h⟩ := hst
    exact ⟨sxs, rxs, h.of_same_buffers rfl rfl⟩
  | reset _ _ hf => exact fail_storage inst hst hf

theorem recv_one_storage (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N}
    {tcp tcp' : S} {make make' : M} {ready : Usize} {out : StepOutcome}
    (hst : HasStorage view limits s)
    (hcall : State.recv_one inst asMut cl facade mk s tcp make ready = ok (out, s', tcp', make')) :
    HasStorage view limits s' := by
  obtain ⟨sxs, rxs, h⟩ := hst
  cases (state_recv_one_effect inst asMut cl facade mk s tcp make ready out s' tcp' make').mp hcall with
  | allocNone _ | badBuffer _ _ _ _ | getMutNone _ _ _ _ _ _ _
  | dataZero _ _ | empty _ _ => exact ⟨sxs, rxs, h⟩
  | pushed _ _ _ _ _ hpush =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law h.recv_rep _
    obtain ⟨hp0, hlim0, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    exact ⟨sxs, rxs ++ [_], {
      send_rep := h.send_rep, recv_rep := hspec0.1
      send_lim := h.send_lim, recv_lim := hlim0.trans h.recv_lim
    }⟩
  | pushRefused _ _ _ _ _ hpush =>
    obtain ⟨r0, b0, hps⟩ := BuffersProofs.push_spec inst view law h.recv_rep _
    obtain ⟨hp0, _, hspec0⟩ := hps
    rw [hp0] at hpush; simp only [ok.injEq, Prod.mk.injEq] at hpush
    obtain ⟨hr0, hb0⟩ := hpush; subst hr0; subst hb0
    exact ⟨sxs, rxs, h.of_same_buffers rfl hspec0.2.1⟩
  | finished _ _ => exact ⟨sxs, rxs, h.of_same_buffers rfl rfl⟩
  | reset _ _ _ hf => exact fail_storage inst ⟨sxs, rxs, h⟩ hf

theorem drive_recv_loop_storage (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N}
    {tcp tcp' : S} {make make' : M} {moved moved' : Bool} {rem : Usize}
    (hst : HasStorage view limits s)
    (hrun : DriveRecvLoopRun inst asMut cl facade mk s tcp make moved rem s' tcp' make' moved') :
    HasStorage view limits s' := by
  induction hrun with
  | zero => exact hst
  | probeMoved _ _ hpr => exact probe_recv_end_storage inst facade hst hpr
  | probeIdle _ _ hpr => exact probe_recv_end_storage inst facade hst hpr
  | noRoom _ _ _ _ => exact hst
  | recvMore _ _ _ _ hone _ _ ih =>
    exact ih (recv_one_storage inst asMut cl facade mk view law hst hone)
  | recvStopChanged _ _ _ _ hone =>
    exact recv_one_storage inst asMut cl facade mk view law hst hone
  | recvStopIdle _ _ _ _ hone =>
    exact recv_one_storage inst asMut cl facade mk view law hst hone

theorem drive_recv_storage (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {s s' : State B N}
    {tcp tcp' : S} {make make' : M} {moved : Bool}
    (hst : HasStorage view limits s)
    (hcall : State.drive_recv inst asMut cl facade mk s tcp make = ok (moved, s', tcp', make')) :
    HasStorage view limits s' := by
  cases (state_drive_recv_effect inst asMut cl facade mk s tcp make moved s' tcp' make').mp hcall with
  | skipped _ => exact hst
  | probedMoved _ hloop _ _ _ _ hpr =>
    exact probe_recv_end_storage inst facade
      (drive_recv_loop_storage inst asMut cl facade mk view law hst hloop) hpr
  | probedIdle _ hloop _ _ _ _ hpr =>
    exact probe_recv_end_storage inst facade
      (drive_recv_loop_storage inst asMut cl facade mk view law hst hloop) hpr
  | done _ hloop _ _ =>
    exact drive_recv_loop_storage inst asMut cl facade mk view law hst hloop

theorem drive_reset_storage (inst : core.convert.AsRef B (Slice U8))
    (facade : TcpSocketFacade S) {view : B → Slice U8} {limits : ByteStream.Ownership.Limits}
    {s s' : State B N} {tcp : S} {moved : Bool}
    (hst : HasStorage view limits s)
    (hcall : State.drive_reset inst facade s tcp = ok (moved, s')) :
    HasStorage view limits s' := by
  cases (state_drive_reset_effect inst facade s tcp moved s').mp hcall with
  | closed _ => exact hst
  | reset _ _ _ _ hf => exact fail_storage inst hst hf
  | okOpen _ _ _ => exact hst

/-- End-to-end `SocketStream.drive` preserves bounded storage on both queues. -/
theorem stream_drive_storage (inst : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (cl : core.clone.Clone B)
    (facade : TcpSocketFacade S) (mk : MakeBuffer M B)
    (view : B → Slice U8) (law : OctetsProofs.BufferView inst view)
    {limits : ByteStream.Ownership.Limits} {st st' : SocketStream B N}
    {tcp tcp' : S} {make make' : M} {moved : Bool}
    (hst : HasStorage view limits st.state)
    (hcall : SocketStream.drive inst asMut cl facade mk st tcp make =
      ok (moved, st', tcp', make')) :
    HasStorage view limits st'.state := by
  cases (stream_drive_effect inst asMut cl facade mk st tcp make moved st' tcp' make').mp hcall with
  | step h1 h2 h3 h4 h5 =>
    have hp1 := drive_abort_storage inst facade hst h1
    have hp2 := drive_send_storage inst facade hp1 h2
    have hp3 := drive_recv_storage inst asMut cl facade mk view law hp2 h3
    have hp4 := drive_reset_storage inst facade hp3 h4
    obtain ⟨ev, _, hst'⟩ := (stream_refresh_effect inst cl _ st').mp h5
    subst hst'
    exact hp4

#print axioms storage_memory_bounds
#print axioms new_storage
#print axioms fail_storage
#print axioms take_storage
#print axioms control_total
#print axioms control_storage
#print axioms give_storage
#print axioms drive_abort_storage
#print axioms send_one_storage
#print axioms drive_send_storage
#print axioms drive_recv_storage
#print axioms drive_reset_storage
#print axioms stream_drive_storage

end SocketProofs
