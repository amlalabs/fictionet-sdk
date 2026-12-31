import StackProofs.Top.Accept.TcpAddDenied
import StackProofs.Top.Accept.TcpFreePlaces

/-! # Why there is no place for a new TCP socket

`StandsWith.no_place`: where `add_tcp` answers no, there is a reason that `NoTcpPlace` names. No other reason is left: a
place that was never given out is free, and TCP refuses a free row no memory of a size that it can use. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackEffect (TcpRowSuits)
open TcpLayerTopJoin (TcpSettleEv)

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {before : p.State} {o : Offsets} {s : Settings} {n : Nat} {m : PublicModel p} {g : Program}
  {r more : Records} {denied : Denied → Prop}
  {buffers : sockets.layout.TcpBuffers}

/-- Steps after which there are as many places change none of the reasons, where places that have their memory from the start
keep it. -/
theorem NoTcpPlace.later (no : NoTcpPlace s r g denied buffers) (places : tcpPlacesNow s (r.and more) = tcpPlacesNow s r)
    (quiet : s.tcpAtOpen = false → ∀ e ∈ more.tcpLog, ∀ slot, e.fitted slot = none) :
    NoTcpPlace s (r.and more) g denied buffers := by
  cases no with
  | taken all stays =>
    refine .taken (fun row inside => (all row (places ▸ inside)).imp_right fun no => ?_) (places ▸ stays)
    cases atOpen : s.tcpAtOpen <;> simp only [TcpMemoryAt, atOpen, Bool.false_eq_true, ↓reduceIte] at no ⊢
    · rwa [placeMemory_quiet fun e member => quiet atOpen e member _]
    · exact no
  | memory atOpen places asked no => exact .memory atOpen places asked no
  | misfit no => exact .misfit no

/-- Steps that put no memory in a place change none of the reasons. -/
theorem NoTcpPlace.and (no : NoTcpPlace s r g denied buffers) (quiet : ∀ e ∈ more.tcpLog, ∀ slot, e.fitted slot = none) :
    NoTcpPlace s (r.and more) g denied buffers := by
  have places : tcpPlacesNow s (r.and more) = tcpPlacesNow s r :=
    have ⟨start, fits⟩ := tcpPlacesNow_le.mp (le_refl (tcpPlacesNow s r))
    (tcpPlacesNow_le.mpr ⟨start, fun e member slot _ fitted => (List.mem_append.mp member).elim
      (fun old => fits e old slot _ fitted) fun new => nomatch (quiet e new slot).symm.trans fitted⟩).antisymm tcpPlacesNow_mono
  exact no.later places fun _ => quiet

/-- `add_tcp` answers no for a reason that the text names. -/
theorem StandsWith.no_place (stands : StandsWith o s n before m g r) {e : sockets.Full} {added : p.Sockets}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Err e, added)) :
    NoTcpPlace s r g (TcpStorageDenies before.sockets.tcp added.tcp) buffers := by
  have laws := p.storage.tcpLayer
  have sized := stands.table.seated.sized
  have atOpen_ := stands.places.atOpen
  obtain ⟨rows, es, counted, read, length, -⟩ := id sized
  have counted := (StackEffect.tcpSockets_rows_eq before.sockets.tcp).trans counted
  -- A place that is not taken suits a socket, where the buffers asked for are no larger than its own.
  have suits {row : U32} (inside : row.val < es.length) (untaken : ¬ TcpPlaceTaken g row)
      {least : fictionet_layer_tcp.memory.BufferSizes}
      (receive : least.receive_bytes.val ≤ (placeMemory s r row).receive_bytes.val)
      (send : least.send_bytes.val ≤ (placeMemory s r row).send_bytes.val) :
      TcpRowSuits p.tcp before.sockets.tcp least (UScalar.cast .Usize row) :=
    have ⟨sizes, narrow⟩ := stands.place_sizes read inside
    { inside := ⟨rows, counted, by rwa [u32_cast_usize_val, ← length]⟩
      free := (stands.taken_or_free read inside).resolve_left untaken
      holds := ⟨_, sizes, receive, send, narrow⟩ }
  have reaches {row : U32} (inside : row.val < tcpPlacesNow s r) : row.val < es.length :=
    inside.trans_le (stands.places.reaches es read).1
  have open_ (none_ : ∀ at_, ¬ TcpRowSuits p.tcp before.sockets.tcp ⟨0#usize, 0#usize⟩ at_) {row : U32}
      (inside : row.val < es.length) : TcpPlaceTaken g row := by
    by_contra untaken
    exact none_ _ (suits inside untaken (Nat.zero_le _) (Nat.zero_le _))
  cases atOpen : s.tcpAtOpen with
  | false =>
    rw [atOpen] at atOpen_
    obtain ⟨_, looked⟩ := StackEffect.add_tcp_refused laws p.storage.tcpMemory p.storage.tcpEntries sized add
    generalize is : none = found at looked
    generalize added.tcp = last at looked ⊢
    cases looked with
    | kept _ looked =>
      subst is
      obtain ⟨_, again, none_⟩ := StackEffect.tcpSockets_free_row_spec laws counted read
        ⟨buffers.receive_bytes, buffers.send_bytes⟩
      cases Library.ok_inj (looked.symm.trans again)
      refine .taken (fun row inside => or_iff_not_imp_left.mpr fun untaken => ?_) fun yes => nomatch atOpen.symm.trans yes
      rintro ⟨_, at_⟩
      rw [TcpMemoryAt, atOpen] at at_
      obtain ⟨rfl, receive, send⟩ := at_
      exact none_ _ (suits (reaches inside) untaken receive send)
    | full gives | free gives | made gives => cases Library.ok_inj (atOpen_.symm.trans gives)
  | true =>
    cases add_tcp_denied stands.reached.tcpLive stands.table.toTcpRowsNumbered (atOpen ▸ atOpen_) add with
    | place none_ no => exact .taken (fun row inside => .inl (open_ none_ (reaches inside))) fun _ => .inl no
    | unnamed none_ again many =>
      -- A place past those of the records was never given out.
      cases Library.ok_inj (counted.symm.trans again)
      refine .taken (fun row inside => .inl (open_ none_ (reaches inside))) fun _ => .inr (Nat.lt_of_not_le fun few => ?_)
      obtain ⟨row, is⟩ : ∃ row : U32, row.val = tcpPlacesNow s r :=
        ⟨.ofNatCore _ (few.trans_lt (by simp [U32.max, U32.numBits])), UScalar.ofNatCore_val_eq _⟩
      exact (stands.taken_inside (open_ none_ (length ▸ is.trans_lt (few.trans_lt many)))).ne is
    | memory asked no => exact .memory atOpen _ asked no
    | misfit long => exact .misfit long

/-- The same on the record after the call: it put no memory in a place. -/
theorem StandsWith.no_place_after {calls : List (TcpLayerTopJoin.TcpSettleCall × TcpLayerTopJoin.TcpSettleAnswer)}
    {steps : List TcpSettleEv} (stands : StandsWith o s n before m g r) {e : sockets.Full} {added : p.Sockets}
    (add : sockets.SocketSet.add_tcp p.tcp p.udp before.sockets buffers = ok (.Err e, added))
    (named : tcpAddCalls p.tcp before.sockets.tcp buffers = ok calls) (onRecord : CallsOnRecord m.tcpLog calls steps)
    (log : more.tcpLog = steps) : NoTcpPlace s (r.and more) g (TcpStorageDenies before.sockets.tcp added.tcp) buffers :=
  (stands.no_place add).and fun e member slot => Option.eq_none_iff_forall_ne_some.mpr fun _ fitted => by
    obtain ⟨_, _, came⟩ := onRecord.fitted e (log ▸ member) slot _ fitted
    obtain ⟨_, _, is⟩ := stands.unsettled add named _ came
    cases is

end StackAccept
