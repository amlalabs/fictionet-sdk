import LinkLayer.Effect.Pull
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.ReadySteps
import LinkLayer.Top.OpenLookup
import LinkLayer.Top.Waits

/-! # A lookup whose end IP hears of

`LookupOwed link address`: the row of `address` is open, or Link owes IP a notice. Every step of a call keeps it
(`lookupOwedKeeper`) but an ARP packet and the notice IP takes: a row fails only when its notice is queued. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp LinkLayerReady LinkLayerProgress

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {address : U32} {now : U64}

/-- The row of `address` waits for its answer. -/
def RowOpen (link : lm.State) (address : U32) : Prop :=
  ∃ row ∈ link.neighbours.val, isPending row.kept ∧ row.address = address

/-- The row of `address` is open, or Link owes IP a notice; the queue and the table are in order, and Link has an address
to ask from. -/
structure LookupOwed (link : lm.State) (address : U32) : Prop where
  ready : LinkReady link
  table : LinkCoherent link ∧ Distinct link
  addressed : 0 < link.addresses_len.val
  owed : 0 < link.owed_up_len.val ∨ RowOpen link address

/-- One row written that stays open if it was, for its own address. -/
private theorem RowOpen.written {i : Nat} {old row : Neighbour} (held : RowOpen a address)
    (here : a.neighbours.val[i]? = some old) (wrote : b.neighbours.val = a.neighbours.val.set i row)
    (same : isPending old.kept → isPending row.kept ∧ row.address = old.address) : RowOpen b address := by
  obtain ⟨n, member, open_, named⟩ := held
  obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
  have there : a.neighbours.val[j]? = some n := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
  by_cases this : i = j
  · subst this
    obtain rfl := Option.some.inj (there.symm.trans here)
    obtain ⟨opened, address_⟩ := same open_
    exact ⟨row, by rw [wrote]; exact List.mem_set inside row, opened, address_.trans named⟩
  · exact ⟨n, List.mem_of_getElem? (by rw [wrote]; exact (List.getElem?_set_ne this).trans there), open_, named⟩

/-- `b` owes no fewer notices than `a`, and has its open rows. -/
theorem LookupOwed.owed_of (held : LookupOwed a address) (notices : a.owed_up_len.val ≤ b.owed_up_len.val)
    (rows : RowOpen a address → RowOpen b address) : 0 < b.owed_up_len.val ∨ RowOpen b address :=
  held.owed.imp (·.trans_le notices) rows

theorem rowOpen_of_rows (rows : b.neighbours = a.neighbours) (held : RowOpen a address) : RowOpen b address := by
  unfold RowOpen
  rwa [rows]

/-- The pass over the due rows queues a notice for each row it fails. -/
private theorem LookupOwed.failDueArp (held : LookupOwed a address) (ran : Link.fail_due_arp lm.mem a now = ok b) :
    0 < b.owed_up_len.val ∨ RowOpen b address := by
  obtain ⟨_, failed, run, scan⟩ := fail_due_arp_read a now held.ready.owed_up_start held.ready.owed_up_len
  obtain rfl := Library.ok_inj (run.symm.trans ran)
  have queued := scan.len_eq
  cases failed with
  | nil => rw [scan.nil_eq]; exact held.owed
  | cons _ _ => exact .inl (by simp only [List.length_cons] at queued; omega)

/-- The row a lookup takes, and the ARP timer, are all that the last part of it writes. -/
theorem _root_.LinkEffect.Resolve4Tail.keeps {s : lm.State} {at_ count p : Usize}
    (tail : Resolve4Tail lm.mem s address at_ count p b) :
    LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] s b := by
  cases tail with
  | noCredit _ _ _ _ => exact .refl _ _
  | write _ _ _ _ forget _ _ _ ask =>
    rw [forget_neighbour_hint_eq, ok.injEq] at forget
    subst forget
    frame_same using ask_at_keeps_parts lm.mem ask

/-- A lookup first runs any due ARP failures, then writes the ARP table and its timer alone. -/
theorem resolve4_due_split {other : U32} (ran : Link.resolve4 lm.mem a now other = ok b) :
    b = a ∨ ∃ s1, Resolve4Due lm.mem a now s1 ∧
      LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .arpDue] s1 b := by
  cases (resolve4_effect lm.mem a now other b).mp ran with
  | group _ => exact .inl rfl
  | failed _ _ due | unaddressed _ _ _ due | held _ _ _ _ _ _ _ due => exact .inr ⟨_, due, .refl _ _⟩
  | full _ _ _ _ _ _ _ _ _ ask due => exact .inr ⟨_, due, by frame_same using ask_at_keeps_parts lm.mem ask⟩
  | taken _ _ _ _ _ _ tail due => exact .inr ⟨_, due, tail.keeps⟩

/-- A lookup that leaves no notice owed ended none first. -/
theorem _root_.LinkEffect.Resolve4Due.same {s : lm.State} (due : Resolve4Due lm.mem a now s) (ready : LinkReady a)
    (none_ : s.owed_up_len.val = 0) : s = a := by
  cases due with
  | skip => rfl
  | fail _ ran =>
    obtain ⟨_, _, run, scan⟩ := fail_due_arp_read a now ready.owed_up_start ready.owed_up_len
    obtain rfl := Library.ok_inj (run.symm.trans ran)
    exact (LinkLayerNdCore.arp_scan_keeps_upper_queue scan).2.2 none_

/-- A lookup writes the ARP table, its timer, and notices owed up alone. -/
theorem resolve4_keeps_parts {other : U32} (ran : Link.resolve4 lm.mem a now other = ok b) :
    LinkRecord.Keeps [.neighbours, .neighboursUsed, .neighbourHint, .owedUp, .owedUpLen, .arpDue] a b := by
  rcases resolve4_due_split ran with rfl | ⟨s1, due, keeps⟩
  · exact .refl _ _
  · have k1 : LinkRecord.Keeps [.neighbours, .owedUp, .owedUpLen] a s1 := by
      cases due with
      | skip => exact .refl _ _
      | fail _ r => exact fail_due_arp_keeps_parts lm.mem r
    exact (k1.trans keeps).mono (by decide)

/-- A lookup never shrinks the queue of notices owed up. -/
theorem resolve4_owed_up_len_le {other : U32} (ran : Link.resolve4 lm.mem a now other = ok b) :
    a.owed_up_len.val ≤ b.owed_up_len.val := by
  rcases resolve4_due_split ran with rfl | ⟨s1, due, keeps⟩
  · exact le_rfl
  · have h1 : a.owed_up_len.val ≤ s1.owed_up_len.val := by
      cases due with
      | skip => exact le_rfl
      | fail _ r =>
        exact fail_due_arp_preserves (P := fun s => a.owed_up_len.val ≤ s.owed_up_len.val)
          (fun {_ _ _ _ _ places} h queue => h.trans (queue_up_step_kept queue fun _ => up_capacity_places places).notices)
          (fun h _ _ _ => h) le_rfl r
    rw [keeps.owed_up_len]
    exact h1

private theorem LookupOwed.writeRequest {out out' : Slice U8} (held : LookupOwed a address)
    (ran : Link.write_request lm.mem a out = ok (true, b, out')) : 0 < b.owed_up_len.val ∨ RowOpen b address := by
  obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect lm.mem ran
  by_cases last : at_ = count
  · rw [same last]; exact held.owed
  · obtain ⟨_, _, asMut, n, put, _, index, rows⟩ := (other last).rows
    rw [mem_nb_mut, ok.injEq, Prod.mk.injEq] at asMut
    obtain ⟨rfl, rfl⟩ := asMut
    obtain ⟨-, here, wrote⟩ := nb_index_mut_bounds a.neighbours at_ n put index
    have written := (congrArg (·.val) rows).trans (wrote _)
    exact held.owed_of (congrArg (·.val) (other last).keeps.owed_up_len).ge
      (·.written here written fun _ => ⟨rfl, rfl⟩)

private theorem addressedKeeper : Keeper (lm := lm) (fun s => 0 < s.addresses_len.val) (moved := False) :=
  addressKeeper fun same old => old.trans_eq (congrArg (·.2.val) same).symm

/-- Every step of a call keeps the lookup, but an ARP packet, the notice IP takes and new addresses. -/
theorem lookupOwedKeeper : Keeper (lm := lm) (LookupOwed · address) (fun _ => False) False False where
  advance _ held := ⟨linkReadyKeeper.advance trivial held.ready, neighbourReadyKeeper.advance trivial held.table,
    held.addressed, held.owed⟩
  unch held same step := ⟨step.ready held.ready, neighbourReadyKeeper.unch held.table same (step.mono False.elim),
    addressedKeeper.unch held.addressed same step,
    held.owed_of step.notices (rowOpen_of_rows same.1)⟩
  dfs {a b _ _} held ran := ⟨linkReadyKeeper.dfs held.ready ran, neighbourReadyKeeper.dfs held.table ran,
    addressedKeeper.dfs held.addressed ran, by
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => exact held.owed
    | remembered _ _ remember => cases (remember_neighbour_effect lm.mem _ _ _).mp remember; exact held.owed⟩
  resolve4 held clock ran := ⟨linkReadyKeeper.resolve4 held.ready clock ran, neighbourReadyKeeper.resolve4 held.table clock ran,
    addressedKeeper.resolve4 held.addressed clock ran, by
    rcases resolve4_rows held.table clock ran with rfl | ⟨s1, due, -, hlen, rows | ⟨_, _, _, here, wrote, open_, named, own⟩⟩
    · exact held.owed
    · have h1 : 0 < s1.owed_up_len.val ∨ RowOpen s1 address := by
        cases due with
        | skip => exact held.owed
        | fail _ r => exact held.failDueArp r
      exact h1.imp (by rw [hlen]; exact id) (rowOpen_of_rows rows)
    · have h1 : 0 < s1.owed_up_len.val ∨ RowOpen s1 address := by
        cases due with
        | skip => exact held.owed
        | fail _ r => exact held.failDueArp r
      exact h1.imp (by rw [hlen]; exact id)
        (·.written here wrote fun was => ⟨open_, named.trans (own was).1.symm⟩)⟩
  requestHeader {a b o} held ran := ⟨linkReadyKeeper.requestHeader held.ready ran, neighbourReadyKeeper.requestHeader held.table ran,
    addressedKeeper.requestHeader held.addressed ran, by
    cases (request_header_effect lm.mem a o b).mp ran with
    | early _ => exact held.owed
    | scanned _ failed scan =>
      exact (held.failDueArp failed).imp (·.trans_eq (congrArg (·.owed_up_len.val) scan.frame).symm)
        (rowOpen_of_rows (congrArg (·.neighbours) scan.frame))⟩
  writeRequest held ran := ⟨linkReadyKeeper.writeRequest held.ready ran, neighbourReadyKeeper.writeRequest held.table ran,
    addressedKeeper.writeRequest held.addressed ran, held.writeRequest ran⟩
  failDueArp held clock ran := ⟨linkReadyKeeper.failDueArp held.ready clock ran, neighbourReadyKeeper.failDueArp held.table clock ran,
    addressedKeeper.failDueArp held.addressed clock ran,
    held.failDueArp ran⟩
  arp heard _ _ := heard.elim
  notice took _ _ := took.elim

/-- A pull that hands nothing up keeps what the sending side keeps. -/
theorem pull_nothing_preserves {P : lm.State → Prop} {looks : Prop} (K : SendKeeperIf looks now P) (held : P a)
    (ran : lm.takes.pull a now = ok (.Nothing, b)) : P b := by
  by_cases quiet : Quiet a now
  · obtain rfl := (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans ran)).2
    exact held
  · cases (pull_owed_effect lm.mem _ _ _ _).mp ((pull_busy lm.mem quiet).symm.trans ran) with
    | nothing passes => exact (swept_advanced K held passes).holds

/-- A frame that Link does not take itself keeps what the sending side keeps. -/
theorem arrive_passes_preserves {P : lm.State → Prop} (K : SendKeeper now P)
    {below : fictionet_interface_frames.Wire (Slice U8)}
    {answer : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) fictionet_interface_frames.Device}
    (held : P a) (ran : lm.takes.arrive a now below = ok (answer, b)) (more : answer ≠ .Done) : P b := by
  rcases arrive_passes ran more with rfl | advance
  · exact held
  · exact (K.start held advance).holds

/-- Where Link has an address, its ARP timer is set to the next request, or the end, of every open row. -/
def RowsDue (link : lm.State) : Prop :=
  0 < link.addresses_len.val → ∀ n ∈ link.neighbours.val, isPending n.kept →
    link.arp_due.val ≤ activeAt (arpRetryAt n)

/-- An open row rests until the timer. -/
theorem RowsDue.rests (due : RowsDue a) (addressed : 0 < a.addresses_len.val) {n : Neighbour} (row : n ∈ a.neighbours.val)
    (open_ : isPending n.kept) {t : U64} (soon : t.val < a.arp_due.val) : t.val < restsUntil n := by
  rw [restsUntil, ite_eq_left open_]
  exact (soon.trans_le (due addressed n row open_)).trans_le (Nat.min_le_left _ _)

/-- Until Link's wake the lookup waits. -/
theorem LookupOwed.waits (held : LookupOwed a address) (due : RowsDue a) (free : a.deferred ≠ .At a.now) {wake t : U64}
    (wakes : lm.layer.wake a = ok wake) (soon : t.val < wake.val) : Waits4 a address t := by
  obtain ⟨-, none_, timer, -⟩ := link_quiet free wakes soon
  obtain ⟨n, row, open_, named⟩ := held.owed.resolve_left (by omega)
  exact .inl ⟨n, row, open_, named, due.rests held.addressed row open_ timer⟩

/-- Link names a time to wake at while IP is to hear of the end of a lookup. -/
theorem LookupOwed.wakes (held : LookupOwed a address) (due : RowsDue a) (free : a.deferred ≠ .At a.now) {wake : U64}
    (wakes : lm.layer.wake a = ok wake) : wake.val < U64.max := by
  by_contra never
  obtain ⟨-, none_, timer, -⟩ := link_quiet (past := U64.max - 1) free wakes (by scalar_tac)
  obtain ⟨n, row, open_, -⟩ := held.owed.resolve_left (by omega)
  have := (due held.addressed n row open_).trans (Nat.min_le_right _ _)
  omega

end LinkLayerTop
