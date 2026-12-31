import StackProofs.Acceptance.WholeStack

/-! # Listeners that keep fewer places than asked for, or lose one

A listener has as many sockets that listen as its backlog says, and hands its clients over in order. Refused are

* a stack that opens a listener with fewer sockets than its backlog (`fewer_refuted`) or with one that does not listen
  (`deaf_refuted`), or that turns down the opening and keeps some of them (`kept_on_full_refuted`)
  or though there is room for the backlog (`turned_down_refuted`);
* a stack whose `accept` hands a client over and leaves its place empty though it could have another (`place_left_empty_refuted`);
* a stack whose `accept` hands over a socket whose handshake is not done (`unfinished_refuted`);
* a stack that makes a place for no socket of the call (`spare_place_refuted`);
* a stack that closes a listener and leaves one of its sockets open (`one_left_open_refuted`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open TcpProtoSpec TcpProtoSpec.HostForm

set_option autoImplicit false

namespace StackAccept

variable {o : Offsets} {s : Settings} {r now : Records} {step : Step} {calls : List UserCall} {g g' : Program}
  {listener kept : sockets.listener.Listening} {at_ : sockets.ListenEndpoint} {backlog : Usize}
  {buffers : sockets.layout.TcpBuffers} {options : sockets.tcp.TcpOptions}

theorem fewer_refuted (fewer : listener.held ≠ backlog) :
    ¬ OpensListener o s r step calls g g' at_ backlog buffers options (.Ok listener) :=
  fun opens => fewer opens.2.2.1

/-- There is one LISTEN on record for each socket. -/
private theorem Fills.opens (fills : Fills o s r step calls g listener g' kept) :
    calls.countP UserCall.gotName + listener.held.val = kept.held.val := by
  induction fills with
  | socket _ one _ options listen _ ih =>
    obtain ⟨-, -, -, sets, -⟩ := options
    obtain ⟨-, _, _, ⟨_, _, rfl, around⟩, -⟩ := listen
    have none_ {old new} {l : List UserCall} (all : ∀ c ∈ l, AroundOpen old new c) : l.countP UserCall.gotName = 0 :=
      List.countP_eq_zero.mpr fun c mem => by have := all c mem; cases c <;> simp_all [AroundOpen, UserCall.gotName]
    have setting := (List.countP_eq_zero (p := UserCall.gotName)).mpr fun c mem => by
      obtain ⟨_, _, rfl, -⟩ | ⟨_, _, rfl⟩ := sets c mem <;> exact Bool.false_ne_true
    rw [List.countP_append, List.countP_append, List.countP_append, List.countP_cons, setting,
      none_ fun c mem => around c (List.mem_append_left _ mem), none_ fun c mem => around c (List.mem_append_right _ mem)]
    simp only [joinedBy, UserCall.gotName] at ih ⊢
    grind
  | _ => simp

theorem deaf_refuted (other : calls.countP UserCall.gotName ≠ backlog.val) :
    ¬ OpensListener o s r step calls g g' at_ backlog buffers options (.Ok listener) := by
  rintro ⟨-, -, rfl, fills⟩
  exact other (by simpa using fills.opens)

theorem kept_on_full_refuted (more : g'.tcps ≠ g.tcps) :
    ¬ OpensListener o s r step calls g g' at_ backlog buffers options (.Err .Full) := by
  rintro ⟨-, -, _, _, _, _, -, -, -, same, -⟩
  exact more same

/-- There is room for `n` more sockets with `buffers`: TCP has a name left, and the storage refused nothing and a handle can
name one place more, or, where places keep what they came with, so many of them are free and large enough. -/
structure RoomFor (s : Settings) (r : Records) (step : Step) (g : Program) (buffers : sockets.layout.TcpBuffers) (n : Nat) :
    Prop where
  names : ¬ NamesUsed r
  fit : ¬ TcpMisfit buffers
  places : if s.tcpAtOpen then (∀ what, ¬ step.denied what) ∧ tcpPlacesNow s r ≤ U32.max
    else ∃ free : List U32, free.Nodup ∧ n ≤ free.length ∧ ∀ row ∈ free, row.val < tcpPlacesNow s r ∧
      ¬ TcpPlaceTaken g row ∧ ∃ memory, TcpMemoryAt s r row buffers memory

/-- What a place is taken by did not change. -/
private theorem RoomFor.same_ {n m : Nat} (room : RoomFor s r step g buffers n) (less : m ≤ n) (tcps : g'.tcps = g.tcps)
    (rows : g'.tcpRows = g.tcpRows) (leaving : g'.leaving = g.leaving) : RoomFor s r step g' buffers m where
  names := room.names
  fit := room.fit
  places := by
    have places := room.places
    split
    next atOpen => rwa [ite_eq_left atOpen] at places
    next fixed =>
      rw [ite_eq_right fixed] at places
      obtain ⟨free, once, long, are⟩ := places
      exact ⟨free, once, less.trans long, by simpa only [TcpPlaceTaken, tcps, rows, leaving] using are⟩

/-- With room for one more, there is a place. -/
private theorem RoomFor.place {n : Nat} (room : RoomFor s r step g buffers n) (some_ : 0 < n) :
    ¬ NoTcpPlace s r g step.denied buffers := by
  have places := room.places
  rintro (⟨all, stays⟩ | ⟨atOpen, _, -, no⟩ | no)
  · split at places
    next atOpen => exact (stays atOpen).elim (places.1 _) places.2.not_gt
    next =>
      obtain ⟨free, -, long, are⟩ := places
      obtain ⟨below, open_, fits⟩ := are _ (List.getElem_mem (some_.trans_le long))
      exact (all _ below).elim open_ (· fits)
  · exact (ite_eq_left atOpen ▸ places).1 _ no
  · exact room.fit no

/-- One of them is taken by the socket `h`. -/
private theorem RoomFor.next {n m : Nat} {h : sockets.TcpHandle} (room : RoomFor s r step g buffers n) (less : m + 1 ≤ n)
    (tcps : g'.tcps = h :: g.tcps) (rows : g'.tcpRows = h.row :: g.tcpRows)
    (leaving : g'.leaving = g.leaving ++ ((g.nm h).map (h.row, ·)).toList) : RoomFor s r step g' buffers m where
  names := room.names
  fit := room.fit
  places := by
    have places := room.places
    split
    next atOpen => rwa [ite_eq_left atOpen] at places
    next fixed =>
      rw [ite_eq_right fixed] at places
      obtain ⟨free, once, long, are⟩ := places
      refine ⟨free.erase h.row, once.erase _, by have := List.le_length_erase (a := h.row) (l := free); omega,
        fun row has => ?_⟩
      obtain ⟨other, has⟩ := once.mem_erase_iff.mp has
      obtain ⟨below, open_, fits⟩ := are row has
      refine ⟨below, fun taken => open_ ?_, fits⟩
      rw [TcpPlaceTaken, tcps, rows, leaving] at taken
      rcases taken with ⟨k, has, at_⟩ | ⟨x, has, at_⟩ | often
      · exact .inl ⟨k, (List.mem_cons.mp has).resolve_left fun is => other (is ▸ at_.symm), at_⟩
      · refine .inr (.inl ⟨x, (List.mem_append.mp has).resolve_right fun new => ?_, at_⟩)
        obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp new)
        exact other at_.symm
      · exact .inr (.inr (by rwa [List.count_cons_of_ne other.symm] at often))

/-- Then the listener has its whole backlog. -/
private theorem Fills.whole_of_room (fills : Fills o s r step calls g listener g' kept)
    (room : RoomFor s r step g listener.buffers (listener.backlog.val - listener.held.val)) :
    listener.backlog ≤ kept.held := by
  induction fills with
  | whole enough => exact enough
  | place short none_ => exact (room.place (by scalar_tac) none_).elim
  | names _ used => exact (room.names used).elim
  | socket short one add options listen _ ih =>
    obtain ⟨-, -, -, -, _, -, rfl⟩ := add
    obtain ⟨-, rfl, -⟩ := options
    obtain ⟨-, _, _, -, -, rfl, -⟩ := listen
    exact ih (room.next (by simp only [joinedBy]; scalar_tac) rfl rfl rfl)

/-- A stack that turns a listener down though there was room for its backlog. -/
theorem turned_down_refuted (room : RoomFor s r step g buffers backlog.val) :
    ¬ OpensListener o s r step calls g g' at_ backlog buffers options (.Err .Full) := by
  rintro ⟨-, -, _, _, _, _, -, fills, short, -, -⟩
  exact (show ¬ backlog ≤ _ from not_le_of_gt short) (fills.whole_of_room room)

/-- To pass over a socket takes and frees no place. -/
private theorem PassesOver.places {list : List sockets.TcpHandle} {left : Program} {ready : Bool}
    (passes : PassesOver o s r step now at_ calls g list left ready) :
    left.tcps = g.tcps ∧ left.tcpRows = g.tcpRows ∧ left.leaving = g.leaving := by
  induction passes with
  | none => exact ⟨rfl, rfl, rfl⟩
  | waits _ _ _ ih => exact ih
  | again _ _ listen _ ih =>
    rename_i answer _ _ _
    cases answer with
    | Ok => obtain ⟨-, _, _, -, -, rfl, -⟩ := listen; exact ih
    | Err => obtain ⟨-, -, rfl⟩ := listen; exact ih

theorem place_left_empty_refuted {h : sockets.TcpHandle}
    (room : RoomFor s r step g listener.buffers (listener.backlog.val - listener.held.val + 1))
    (short : kept.held < listener.backlog) : ¬ Accepts o s r step now calls g g' listener kept (.Ok (some h)) := by
  rintro ⟨_, _, _, _, _, _, -, -, passes, -, -, -, _, held, fills⟩
  obtain ⟨tcps, rows, leaving⟩ := passes.places
  exact (show ¬ listener.backlog ≤ kept.held from not_le_of_gt short)
    (fills.whole_of_room (room.same_ (by simp only [leftBy]; omega) tcps rows leaving))

theorem unfinished_refuted {h : sockets.TcpHandle} (unfinished : ∀ nm, g.nm h = some nm →
      ¬ ConnectionNow o s now nm fun c log => handshakeDone c.agreed log = true) :
    ¬ Accepts o s r step now calls g g' listener kept (.Ok (some h)) := by
  rintro ⟨_, _, _, _, _, _, -, -, -, -, -, ⟨nm, named, done⟩, -⟩
  exact unfinished nm named done

/-- The call opened sockets on the places `given`, and made another one. -/
theorem spare_place_refuted {more : Records} {told : Program} {call : ProgramCall} {given : List U32} {row : U32}
    (opened : told.tcpRows = given ++ g.tcpRows) (new : tcpPlacesNow s r ≤ row.val)
    (made : row.val < tcpPlacesNow s (r.and more)) (open_ : ¬ TcpPlaceTaken g row) (spare : row ∉ given) :
    ¬ MakesTcpPlace s r more g told call := by
  rintro (same_ | ⟨-, ⟨_, is, all⟩, -⟩)
  · omega
  · obtain rfl := List.append_cancel_right (opened.symm.trans is)
    exact (all row made).elim open_ spare

/-- A socket that is given up is gone, and none comes. -/
private theorem GivesUp.gone {gently : Bool} {list : List sockets.TcpHandle} {answer}
    (gives : GivesUp o s r step gently now calls g list g' answer) (ok_ : answer = .Ok ()) :
    ∀ h ∈ g'.tcps, h ∈ g.tcps ∧ h ∉ list := by
  induction gives with
  | all => simp
  | unknown => cases ok_
  | release _ gives _ ih | remove _ gives _ ih =>
    obtain rfl : _ = Program.withoutTcp _ _ := by first | exact gives.2.1 | exact gives.2.2
    intro k has
    obtain ⟨left, not_⟩ := ih ok_ k has
    obtain ⟨has, other⟩ := List.mem_filter.mp left
    exact ⟨has, List.not_mem_cons_of_ne_of_not_mem (by simpa using other) not_⟩

theorem one_left_open_refuted {gently : Bool} {h : sockets.TcpHandle} {list : List sockets.TcpHandle} (mem : h ∈ list)
    (open_ : h ∈ g'.tcps) : ¬ GivesUp o s r step gently now calls g list g' (.Ok ()) :=
  fun gives => (gives.gone rfl h open_).2 mem

end StackAccept
