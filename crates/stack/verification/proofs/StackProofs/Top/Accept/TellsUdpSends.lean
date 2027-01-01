import StackProofs.Effect.SocketViewCalls
import StackProofs.Top.Accept.KeepsUdpSends
import StackProofs.Top.Accept.TellsCalls
import StackProofs.Top.Accept.UdpSendFull
import StackProofs.Top.Accept.UdpSendQueued

/-! # `Tells` for the SENDs of a UDP socket and for its room given up

`tellsCall_send` is what the four calls share: one that queued no datagram showed nothing, and one that did put the
datagram on record and nothing else. With it `TellsCall` is proved for `send_slice`, `send_room`, `send_written`
and `give_up_room`, whatever they answer. That the host's own addresses are of the kinds an interface takes
(`AddressesHeld`) is what stands at every state of a run. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before after : p.State} {o : Offsets} {s : Settings} {g : Program} {n : Nat}
  {r : Records} {m : PublicModel p} {set : p.Sockets} {handle : sockets.UdpHandle} {slot : Usize}
  {entry : sockets.UdpEntry}

theorem tellsCall_send {call : PublicCall p before after} (send : onUdpSend (shownBy call) = true)
    (same : after.ifaceState = before.ifaceState) (sends : PublicUdpSend → Prop)
    (named : ∀ {m next : PublicModel p} {seen : List (PublicObservation p)}, call.UdpMadeOf m next seen →
      ∃ sent, sends sent ∧ UdpSendMade m sent next seen)
    (refused : ∀ {denied : Denied → Prop} {n : Nat} {m : PublicModel p} {g : Program} {r : Records},
      StandsWith o s n before m g r →
      call.UdpCallsOf m (.ran [] []) →
      ∃ told, TellsUdp s r before.ifaceState.cx.asked before.ifaceState.stack.last_now.val denied [] [] g told
        (shownBy call) ∧
        DraftAsPlaced after.sockets told (shownBy call))
    (queued : ∀ {denied : Denied → Prop} {n : Nat} {m : PublicModel p} {g : Program} {r r' : Records} {sent : PublicUdpSend},
      StandsWith o s n before m g r → sends sent → r'.ipLog = m.ipLog →
      ∃ told, TellsUdp s r' before.ifaceState.cx.asked before.ifaceState.stack.last_now.val denied
        [datagramOf sent] [] g told (shownBy call) ∧
        DraftAsPlaced after.sockets told (shownBy call)) : TellsCall o s call := by
  intro n m next seen g r step items stands saw _ _ shown read
  have addressing : step.addressing = before.ifaceState.cx.asked :=
    Library.ok_inj ((same ▸ shown.addressing).symm.trans (public_context_reads _).addressing)
  have clock : before.ifaceState.stack.last_now.val = msOf step.now := by
    rw [shown.clock_after, same]
    exact StackAcceptJoin.last_now_eq_msOf stands.reached.lower.timeRead
  obtain ⟨noTcp, told, udp, placed⟩ : PublicObservation.tcps seen = [] ∧
      ∃ told, TellsUdp s (r.and (recordsSeen seen items)) before.ifaceState.cx.asked before.ifaceState.stack.last_now.val
        step.denied (acceptedIn items)
        (udpCalls (ordinaryIn items)) g told (shownBy call) ∧ DraftAsPlaced after.sockets told (shownBy call) := by
    rcases saw.send_seen send with ⟨rfl, none_⟩ | made
    · obtain rfl := no_items read rfl
      rw [show recordsSeen (p := p) [] [] = {} from rfl, Records.and_nothing]
      exact ⟨rfl, refused stands none_⟩
    · obtain ⟨sent, sends_, run, added, _, _, events, _, _, rfl⟩ := named made
      obtain ⟨-, -, steps, -, -, tcps, -⟩ := udpSendSeen_others (p := p) run added
      rw [(udpSendSeen_udp run added).2] at read
      have accepted : acceptedIn items = [datagramOf sent] := by rw [read.accepted_eq, events.sends]; rfl
      have calls : udpCalls (ordinaryIn items) = [] := (events.send_items read).noCall.udpCalls_append []
      rw [accepted, calls]
      exact ⟨tcps, queued stands sends_ (by simp [Records.and, recordsSeen, steps, stands.records.ipLog])⟩
  refine ⟨told, ⟨?_, ?_, ?_⟩, by rw [shown.said]; exact placed⟩ <;> rw [shown.said]
  · simp only [recordsSeen, noTcp]
    generalize shownBy call = c at send ⊢
    cases c <;> first | exact rfl | cases send
  · rw [addressing, ← clock]; exact udp
  · generalize shownBy call = c at send ⊢
    cases c <;> first | (cases send; done) | exact nofun

/-! ## The placed datagram -/

private theorem unknown_of_refused (stands : StandsWith o s n before m g r)
    (refused : sockets.udp.UdpSockets.row_of p.udp before.sockets.udp handle = ok (.Err ())) : handle ∉ g.udps :=
  fun held => let ⟨_, named⟩ := (stands.program.udps handle).mp held; not_named_of_refused refused named

/-- It is given up where the entry has no reservation. -/
private theorem draft_gone (none_ : ∀ e, UdpNamed set handle e → e.pending.len = core.num.Usize.MAX) :
    (put g.draft handle none handle).isSome ↔ ∃ e, UdpNamed set handle e ∧ e.pending.len ≠ core.num.Usize.MAX :=
  ⟨fun some_ => by simp [put] at some_, fun ⟨e, named, some_⟩ => (some_ (none_ e named)).elim⟩

/-- It stays where the entries do. -/
private theorem draft_kept (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (entries : set.udp.entries = before.sockets.udp.entries) :
    (g.draft handle).isSome ↔ ∃ e, UdpNamed set handle e ∧ e.pending.len ≠ core.num.Usize.MAX := by
  have named := udpNamed_of_selected minted selected
  have placed := (stands.program.udp handle entry named).placed
  simp only [UdpNamed, UdpEntryAt, entries]
  refine placed.trans ⟨fun some_ => ⟨entry, named, some_⟩, fun ⟨e, ⟨_, ⟨_, read, here⟩, _⟩, some_⟩ => ?_⟩
  obtain ⟨_, ⟨_, read', here'⟩, _⟩ := named
  cases Library.ok_inj (read.symm.trans read')
  cases here.symm.trans here'
  exact some_

/-- A reservation is the datagram the program placed, and its octets lie in the queue. -/
private theorem draft_of_reserved (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (reserved : entry.pending.len ≠ core.num.Usize.MAX) :
    ∃ row written options data, g.draft handle = some (options, data, entry.pending.to) ∧
      written.val = options ++ data ∧ options.length = entry.pending.options.len.val ∧
      UdpRoomLive p.udp before.sockets.udp handle slot row entry.pending written ∧
      (udpTxPlace (udpMemOf p.udp) row.tx entry.pending.len ≠ ok (some entry.pending.place) →
        g.drafted handle < r.ended.length) := by
  have socket := stands.program.udp handle entry (udpNamed_of_selected minted selected)
  obtain ⟨⟨_, _, to_⟩, draft⟩ := Option.isSome_iff_exists.mp (socket.placed.mpr reserved)
  obtain ⟨-, front, rfl⟩ := socket.draft _ _ _ draft
  obtain ⟨_, _, row, _, written, live, parts, ended⟩ := stands.drafts _ _ _ _ draft
  obtain ⟨_, again, rfl⟩ := live.stands.entry
  obtain ⟨rfl, rfl⟩ := selected.unique again
  exact ⟨row, written, _, _, draft, parts, front.symm, live, ended⟩

/-! ## The three calls -/

theorem tellsCall_udpSendSlice (addresses : AddressesHeld before.ifaceState.cx)
    (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (data : Slice U8) (to_ : sockets.udp.UdpTo)
    (answer : core.result.Result Unit sockets.udp.UdpSendError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.send_slice p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle data to_ =
      ok (answer, now)) :
    TellsCall o s (PublicCall.udpSendSlice (p := p) (before := before) handle minted data to_ answer now ran) := by
  rw [StackEffect.udp_view_send_slice] at ran
  have done := udpSockets_send_slice_call p.storage.udpLayer p.storage.udpEntries ran
  cases answer with
  | Ok _ =>
    refine tellsCall_send rfl rfl _ id (fun _ none_ => (none_ : False).elim) fun stands sends log => ?_
    cases sends with
    | slice input fit =>
      cases done with
      | queued selected found goes front _ _ rows =>
        obtain rfl := UScalar.eq_of_val_eq
          (congrArg UScalar.val (core.result.Result.Ok.inj (Library.ok_inj (input.rowOf.symm.trans selected.selected))))
        obtain ⟨_, read, here⟩ := input.entryAt
        obtain ⟨_, read', here'⟩ := selected.read
        cases Library.ok_inj (read.symm.trans read')
        cases here.symm.trans here'
        cases Library.ok_inj (input.rowAt.symm.trans rows.read)
        cases Library.ok_inj (input.source.symm.trans (udpSendEnds_taken found))
        refine ⟨_, ⟨rfl, rfl, _, rfl, ?_⟩, trivial⟩
        rw [← udpFront_now stands.reached stands.program minted selected]
        exact queuedAs_of_ends stands addresses minted log selected rows.read found goes
          (by rw [List.length_append, front, udpWhole_val found, Slice.len_val, Nat.add_comm]) fit rfl front
  | Err why =>
    refine tellsCall_send rfl rfl (fun _ => False) (fun made => (made : False).elim) (fun {_ _ _ g _} stands _ => ?_)
      fun _ none_ => none_.elim
    refine ⟨{ g with draft := put g.draft handle none }, ⟨rfl, rfl, .inr rfl, ?_⟩, draft_gone fun e named => ?_⟩
    · cases done with
      | invalidHandle refused => exact .handle (unknown_of_refused stands refused)
      | refused selected now =>
        exact datagramRefused_of_refused stands addresses minted stands.records.ipLog selected now
      | full selected read found full =>
        exact (full_of_place stands minted selected read (udpSplitEnds_source (udpSendEnds_taken found)).1 full _ _).longer
          (udpWhole_le stands.reached stands.program minted selected _)
    · cases done with
      | invalidHandle refused => exact (not_named_of_refused refused named).elim
      | refused selected _ none_ entries | full selected _ _ _ none_ entries =>
        obtain rfl := (udpEntryAt_written (set := before.sockets) (set' := (before.withUdp now).sockets)
          selected.row entries).mp named.2.1
        exact none_

theorem tellsCall_udpSendRoom (addresses : AddressesHeld before.ifaceState.cx)
    (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64) (len : Usize) (to_ : sockets.udp.UdpTo)
    (answer : core.result.Result (Slice U8) sockets.udp.UdpSendError)
    (back : core.result.Result (Slice U8) sockets.udp.UdpSendError → p.UdpTable) (written : Slice U8)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.send_room p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle len to_ =
      ok (answer, back))
    (length : ∀ lent, answer = .Ok lent → written.length = lent.length) :
    TellsCall o s
      (PublicCall.udpSendRoom (p := p) (before := before) handle minted len to_ answer back written ran length) := by
  rw [StackEffect.udp_view_send_room] at ran
  refine tellsCall_send rfl rfl (fun _ => False) (fun made => (made : False).elim) (fun {_ _ _ g _} stands _ => ?_)
    fun _ none_ => none_.elim
  have done := udpSockets_send_room_call p.storage.udpLayer p.storage.udpEntries ran written length
  rw [show udpRoomReturned answer written = loanReturned answer written by cases answer <;> rfl] at done
  change ∃ told, TellsUdp s _ _ _ _ [] [] g told (.udpRoom handle len to_ (octetsLent (loanReturned answer written))) ∧
    DraftAsPlaced (before.withUdp (back (loanReturned answer written))).sockets told
      (.udpRoom handle len to_ (octetsLent (loanReturned answer written)))
  generalize back (loanReturned answer written) = now at done ⊢
  cases done with
  | invalidHandle refused =>
    exact ⟨_, ⟨rfl, rfl, .inr rfl, .handle (unknown_of_refused stands refused)⟩,
      draft_gone fun e named => (not_named_of_refused refused named).elim⟩
  | refused selected judged kept =>
    exact ⟨g, ⟨rfl, rfl, .inl rfl, datagramRefused_of_refused stands addresses minted stands.records.ipLog selected judged⟩,
      draft_kept stands minted selected (by rw [show now = _ from kept.frame])⟩
  | full selected read found none_ kept =>
    exact ⟨g, ⟨rfl, rfl, .inl rfl, (full_of_place stands minted selected read
      (udpSplitEnds_source (udpSendEnds_taken found)).1 none_ _ _).longer
        (udpWhole_le stands.reached stands.program minted selected _)⟩,
      draft_kept stands minted selected (by rw [show now = _ from kept.frame])⟩
  | room selected found _ _ shown_ _ _ _ rows =>
    exact ⟨_, ⟨rfl, rfl, (length _ rfl).trans shown_.2, by
      rw [udp_row_port stands minted selected rows.read (udpSplitEnds_source (udpSendEnds_taken found)).1]; rfl, rfl⟩,
      trivial⟩

/-- The queue would put the placed datagram elsewhere only once a datagram ended. -/
private theorem written_moved (stands : StandsWith o s n before m g r) (minted : handle.tag ≠ 0#u64)
    (selected : UdpSplitEntryAt p.udp before.sockets.udp handle slot entry)
    (reserved : entry.pending.len ≠ core.num.Usize.MAX) {row : Socket p.U p.P} {now : Option Usize}
    (read : (udpRowsOf p.udp).row before.sockets.udp.udp.rows slot = ok (some row))
    (placed : udpSplitPlace p.udp row entry.pending.len = ok now) (elsewhere : now ≠ some entry.pending.place) :
    g.drafted handle < r.ended.length := by
  obtain ⟨_, _, _, _, -, -, -, live, ended⟩ := draft_of_reserved stands minted selected reserved
  cases Library.ok_inj (read.symm.trans live.stands.read)
  exact ended fun is => elsewhere (Library.ok_inj (placed.symm.trans is))

theorem tellsCall_udpSendWritten (addresses : AddressesHeld before.ifaceState.cx) (handle : sockets.UdpHandle)
    (minted : handle.tag ≠ 0#u64) (answer : core.result.Result Unit sockets.udp.UdpSendError) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.send_written p.udp p.link.mem p.ip.mem before.sockets.udp before.ifaceState handle =
      ok (answer, now)) :
    TellsCall o s (PublicCall.udpSendWritten (p := p) (before := before) handle minted answer now ran) := by
  rw [StackEffect.udp_view_send_written] at ran
  have done := udpSockets_send_written_call p.storage.udpLayer p.storage.udpEntries ran
  cases answer with
  | Ok _ =>
    refine tellsCall_send rfl rfl _ id (fun _ none_ => (none_ : False).elim) fun stands sends log => ?_
    cases sends with
    | written selected read view _ found goes fit =>
      cases done with
      | queued again reserved =>
        obtain ⟨rfl, rfl⟩ := selected.unique again
        obtain ⟨_, _, _, _, draft, parts, front, live, -⟩ := draft_of_reserved stands minted selected reserved
        cases Library.ok_inj (read.symm.trans live.stands.read)
        obtain ⟨_, octets, -, bytes⟩ := live.stands.bytes
        cases Library.ok_inj (view.hpay.symm.trans octets)
        refine ⟨_, ⟨rfl, rfl, _, _, _, _, draft, rfl, ?_⟩, trivial⟩
        exact queuedAs_of_ends stands addresses minted log selected read found goes
          ((congrArg List.length bytes).trans live.stands.length) fit (bytes.trans parts) front
  | Err why =>
    refine tellsCall_send rfl rfl (fun _ => False) (fun made => (made : False).elim) (fun stands _ => ?_)
      fun _ none_ => none_.elim
    refine ⟨_, ⟨rfl, rfl, rfl, ?_⟩, trivial⟩
    cases done with
    | invalidHandle refused => exact .handle (unknown_of_refused stands refused)
    | noRow selected _ missing => exact (udp_row_there stands.reached selected.selected missing).elim
    | noRoom selected none_ =>
      have placed := (stands.program.udp handle _ (udpNamed_of_selected minted selected)).placed
      exact .none_ (.inl (Option.not_isSome_iff_eq_none.mp fun some_ => placed.mp some_ none_))
    | moved selected reserved read placed elsewhere =>
      exact .none_ (.inr (written_moved stands minted selected reserved read placed elsewhere))
    | refused selected reserved _ _ judged =>
      obtain ⟨_, _, _, _, draft, parts, -, live, -⟩ := draft_of_reserved stands minted selected reserved
      refine .judged _ _ _ draft ?_ (ends_now_room judged)
      rw [← List.length_append, ← parts, show List.length _ = _ from live.stands.length]
      exact datagramRefused_of_ends_now stands addresses minted stands.records.ipLog selected judged

theorem tellsCall_giveUpUdpRoom (handle : sockets.UdpHandle) (minted : handle.tag ≠ 0#u64)
    (answer : core.result.Result Unit sockets.InvalidHandle) (now : p.UdpTable)
    (ran : sockets.calls.UdpCallsMutAUdpSockets.give_up_room p.udp before.sockets.udp handle = ok (answer, now)) :
    TellsCall o s (PublicCall.giveUpUdpRoom (p := p) (before := before) handle minted answer now ran) := by
  rw [StackEffect.udp_view_give_up_room] at ran
  refine tellsCall_send rfl rfl (fun _ => False) (fun made => (made : False).elim) (fun stands _ => ?_)
    fun _ none_ => none_.elim
  cases udpSockets_give_up_room_call p.storage.udpEntries ran with
  | refused lookup => exact ⟨_, ⟨rfl, rfl, unknown_of_refused stands lookup, rfl⟩, trivial⟩
  | gone selected =>
    exact ⟨_, ⟨rfl, rfl, (stands.program.udps handle).mpr ⟨_, udpNamed_of_selected minted selected⟩, rfl⟩, trivial⟩

#print axioms tellsCall_udpSendSlice
#print axioms tellsCall_udpSendRoom
#print axioms tellsCall_udpSendWritten
#print axioms tellsCall_giveUpUdpRoom

end StackAccept
