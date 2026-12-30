import DnsEngine.Top.Resolver.Closing
import DnsEngine.Top.Resolver.LookupRuns

/-! # Runs that `ClosesOk` allows and refuses

A lookup asks its server over TCP, on the connection 1. The resolver may close the connection when
the program aborted it (`aborted_ok`). A wrong resolver closes it

* with a query on it inside its wait (`early_close_refuted`);
* before the lookup that asked for it sent its query (`unsent_close_refuted`), also when a query
  over UDP came before (`cut_short_close_refuted`) or after (`udp_after_close_refuted`);
* because of an abort of an older connection with the same key (`old_abort_refuted`);
* a second time after one abort (`second_close_refuted`);
* after the program said that it is closed (`gone_close_refuted`). -/

set_option autoImplicit false

open Dns Dns.ClientWitnesses Dns.Satisfiable

namespace DnsResolver.Witness

/-- A lookup that asks over TCP, and its connection 1. -/
def opened (rest : List Event) : List Event :=
  [.asked 1 { request with tcpFirst := true }, .connect 1 server, .connected 1 server] ++ rest

/-- The program aborts a connection with a query inside its wait, and the resolver closes it. -/
theorem aborted_ok : ClosesOk settings (opened
    [.sent 1 (.tcp 1) (query qN), .aborted 1, .closed 1, .close 1]) := by
  intro i key at_
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> cases at_
  refine .inl ⟨4, by decide, rfl, ⟨2, _, by decide, rfl, fun k after before => ?_⟩,
    fun k after before => ?_⟩
  · obtain rfl : k = 3 := by omega
    simp [opened]
  obtain rfl : k = 5 := by omega
  simp [opened]

variable {events : List Event} {i c : Nat} {q : Question}

private theorem past {k : Nat} {e : Event} (after : c ≤ k) (at_ : events[k]? = some e) :
    e ∈ events.drop c := by
  refine List.mem_of_getElem? (i := k - c) ?_
  rwa [List.getElem?_drop, Nat.add_sub_cancel' after]

/-- Without a message since place `c`, no reply moved a lookup on. -/
private theorem unmoved (none_ : ∀ e ∈ events.drop c, ∀ route m octets, e ≠ .received route m octets) :
    ¬ Moved events 1 0 q c i := by
  rintro ⟨k, _, route, _, r, after, -, ⟨-, -, -, ⟨octets, got, -⟩, -⟩, -⟩
  exact none_ _ (past after.le got) _ _ _ rfl

/-- Without an abort, the resolver may not close the connection 1 at `i` when the lookup, which goes
on, asked for it at `c`, and since then neither sent a query over TCP nor got a message. -/
private theorem pending_refuted {asks : Request} (close : events[i]? = some (.close 1))
    (kept : ¬ Aborted events i 1) (asked : events[0]? = some (.asked 1 asks))
    (live : ∀ e ∈ events, ¬ Frees 1 e) (after : 0 < c) (before : c < i)
    (connect : events[c]? = some (.connect 1 server)) (goes : GoesTo events i server (.tcp 1))
    (none_ : ∀ e ∈ events.drop c, (∀ route m octets, e ≠ .received route m octets) ∧
      ∀ own s, e ≠ .sent 1 (.tcp own) s) : ¬ ClosesOk settings events := by
  intro closes
  obtain ⟨-, -, pending⟩ := (closes i 1 close).resolve_left kept
  rcases pending 0 1 asks c server asked ⟨after.trans before, fun k e _ _ at_ =>
    live e (List.mem_of_getElem? at_)⟩ after before connect goes with
    ⟨k, own, s, low, -, sent, -⟩ | moved | ⟨_, j, route, _, r, low, -, ⟨-, -, -, ⟨_, got, -⟩, -⟩, -⟩
  · exact (none_ _ (past low.le sent)).2 _ _ rfl
  · exact unmoved (fun e mem => (none_ e mem).1) moved
  · exact (none_ _ (past low.le got)).1 _ _ _ rfl

private theorem no_abort (none_ : ∀ e ∈ events, e ≠ .aborted 1) : ¬ Aborted events i 1 :=
  fun ⟨_, _, at_, _⟩ => none_ _ (List.mem_of_getElem? at_) rfl

/-- The connection was closed at `k`, and did not open again. -/
private theorem not_open {k : Nat} (closed : events[k]? = some (.closed 1)) (before : k < i)
    (none_ : ∀ e ∈ events.drop k, ∀ server, e ≠ .connected 1 server) : ¬ IsOpen events i 1 := by
  rintro ⟨j, server, -, at_, last⟩
  rcases Nat.lt_or_ge j k with low | past_
  · exact last k low before closed
  · exact none_ _ (past past_ at_) _ rfl

/-- The connection is closed with a query on it inside its wait. -/
theorem early_close_refuted :
    ¬ ClosesOk settings (opened [.sent 1 (.tcp 1) (query qN), .clock 10, .close 1]) := by
  intro closes
  obtain ⟨-, outstanding, -⟩ := (closes 5 1 rfl).resolve_left (no_abort (by simp [opened]))
  have live : ∀ e ∈ opened [.sent 1 (.tcp 1) (query qN), .clock 10, .close 1], ¬ Frees 1 e := by
    simp [opened, Frees]
  rcases outstanding 0 1 _ 3 _ rfl ⟨by decide, fun k e _ _ at_ =>
      live e (List.mem_of_getElem? at_)⟩ (by decide) (by decide) rfl with
    waited | moved | ⟨_, k, -, after, _, closed⟩
  · exact absurd waited (by decide)
  · exact unmoved (by simp [opened]) moved
  · have := past after.le closed
    simp [opened] at this

/-- The connection is closed before the lookup that asked for it sent anything. -/
theorem unsent_close_refuted : ¬ ClosesOk settings (opened [.close 1]) :=
  pending_refuted (i := 3) (c := 1) rfl (no_abort (by simp [opened])) rfl (by simp [opened, Frees])
    (by decide) (by decide) rfl ⟨2, by decide, rfl, fun _ _ _ _ => by omega⟩ (by simp [opened])

/-- A reply over UDP came back cut short, and the lookup asked for a connection to the server. The
connection is closed before the lookup sent its query on it. -/
theorem cut_short_close_refuted : ¬ ClosesOk settings
    [.asked 1 request, .sent 1 route (query qN),
      .received route { aliasReply with header := { aliasReply.header with tc := true } } 60,
      .connect 1 server, .connected 1 server, .close 1] :=
  pending_refuted (i := 5) (c := 3) rfl (no_abort (by simp)) rfl (by simp [Frees])
    (by decide) (by decide) rfl ⟨4, by decide, rfl, fun _ _ _ _ => by omega⟩ (by simp)

/-- A query over UDP does not count for the connection that was asked for. -/
theorem udp_after_close_refuted :
    ¬ ClosesOk settings (opened [.sent 1 route (query qN), .close 1]) :=
  pending_refuted (i := 4) (c := 1) rfl (no_abort (by simp [opened])) rfl (by simp [opened, Frees])
    (by decide) (by decide) rfl
    ⟨2, by decide, rfl, fun k _ _ _ => by obtain rfl : k = 3 := by omega
                                          simp [opened]⟩
    (by simp [opened, route])

/-- An abort does not count for a later connection with the same key. -/
theorem old_abort_refuted : ¬ ClosesOk settings (opened
    [.aborted 1, .closed 1, .connect 1 server, .connected 1 server, .close 1]) := by
  refine pending_refuted (i := 7) (c := 5) rfl ?_ rfl (by simp [opened, Frees]) (by decide)
    (by decide) rfl ⟨6, by decide, rfl, fun _ _ _ _ => by omega⟩ (by simp [opened])
  rintro ⟨j, before, at_, -, last⟩
  refine (last 6 ?_ (by decide)).2 server rfl
  rcases j with _ | _ | _ | _ | _ | _ | _ | j <;> first | omega | cases at_

/-- One abort allows one close. -/
theorem second_close_refuted : ¬ ClosesOk settings (opened
    [.sent 1 (.tcp 1) (query qN), .aborted 1, .closed 1, .close 1, .closed 1, .close 1]) := by
  intro closes
  rcases closes 8 1 rfl with ⟨j, before, at_, -, last⟩ | ⟨open_, -⟩
  · refine (last 6 ?_ (by decide)).1 rfl
    rcases j with _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | omega | cases at_
  · exact not_open (k := 7) rfl (by decide) (by simp [opened]) open_

/-- A connection that the program said is closed is not closed again. -/
theorem gone_close_refuted : ¬ ClosesOk settings (opened
    [.sent 1 (.tcp 1) (query qN), .closed 1, .close 1]) := fun closes =>
  (closes 5 1 rfl).elim (no_abort (by simp [opened])) fun ⟨open_, _⟩ =>
    not_open (k := 4) rfl (by decide) (by simp [opened]) open_

end DnsResolver.Witness
