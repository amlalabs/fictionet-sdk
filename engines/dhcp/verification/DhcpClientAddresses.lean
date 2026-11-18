import DhcpClientTimer

/-! # The addresses the host may use

`Client::addresses` gives the bound lease's address and, while the
DHCPRELEASE for a released address is still queued and its lease has not
expired, that released address (`ClientState.addresses`, RFC 2131
sections 4.4.5 and 4.4.6).

The Rust does not search its queue for the DHCPRELEASE. It keeps
`release_ahead`, the count of queued outputs up to and including the
newest DHCPRELEASE. `ReleaseAhead` says what that count means against the
spec state's outputs: when it is not 0, the output at that position is a
DHCPRELEASE for the releasing address, and no later output is one. Then
`releaseQueued` holds exactly when the count is not 0 (`queued_iff`), and
`addresses_spec` gives that the translated `addresses` is the spec's.

`ReleaseAhead` holds at the start (`ReleaseAhead.empty`) and is kept by
the three things a call does to the outputs and the releasing lease:
appending outputs that are not a DHCPRELEASE for the releasing address
(`ReleaseAhead.append`), taking the oldest output (`ReleaseAhead.pop`),
and a release (`ReleaseAhead.release`): its DHCPRELEASE goes last, the
count becomes the queue's length, and only outputs that are not a
DHCPRELEASE for the released address follow. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

/-- A queued DHCPRELEASE for `a` (the test inside `releaseQueued`). -/
def releaseFor (a : Dhcp.IPv4) (o : DhcpEngineSpec.ClientOutput) : Bool :=
  match o with
  | .send x => x.message.msgType == .release && x.message.ciaddr == a
  | _ => false

theorem releaseQueued_eq (s : DhcpEngineSpec.ClientState) (a : Dhcp.IPv4) :
    DhcpEngineSpec.releaseQueued s a = s.outputs.any (releaseFor a) := rfl

/-- What the count `k` of outputs up to the newest queued DHCPRELEASE
says about the outputs `os` and the releasing lease `r`: it is at most
the queue's length; when it is not 0 there is a releasing lease, and the
output at position `k` (counting from 1) is a DHCPRELEASE for its
address; and no output after position `k` is one. -/
structure ReleaseAhead (k : Nat) (r : Option DhcpEngineSpec.Lease)
    (os : List DhcpEngineSpec.ClientOutput) : Prop where
  le : k ≤ os.length
  newest : ∀ (hk : 0 < k), ∃ l, r = some l ∧
    releaseFor l.configuration.address (os[k - 1]'(by omega)) = true
  after : ∀ l, r = some l → ∀ i (hi : i < os.length), k ≤ i →
    releaseFor l.configuration.address os[i] = false

theorem ReleaseAhead.empty (r : Option DhcpEngineSpec.Lease) : ReleaseAhead 0 r [] :=
  ⟨le_refl _, fun hk => absurd hk (lt_irrefl 0), fun _ _ i hi => absurd hi (by simp)⟩

/-- With nothing queued, any releasing lease. -/
theorem ReleaseAhead.zero {r : Option DhcpEngineSpec.Lease} {os : List DhcpEngineSpec.ClientOutput}
    (h : ∀ l, r = some l → os.any (releaseFor l.configuration.address) = false) :
    ReleaseAhead 0 r os :=
  ⟨Nat.zero_le _, fun hk => absurd hk (lt_irrefl 0), fun l hl i hi _ => by
    have := h l hl
    rw [List.any_eq_false] at this
    simpa using this _ (List.getElem_mem hi)⟩

/-- A DHCPRELEASE for the releasing address is queued exactly when the
count is not 0. -/
theorem queued_iff {k : Nat} {l : DhcpEngineSpec.Lease} {os : List DhcpEngineSpec.ClientOutput}
    (h : ReleaseAhead k (some l) os) :
    os.any (releaseFor l.configuration.address) = decide (0 < k) := by
  by_cases hk : 0 < k
  · obtain ⟨l', hl', hr⟩ := h.newest hk
    cases hl'
    simp only [hk, decide_true, List.any_eq_true]
    exact ⟨_, List.getElem_mem (by have := h.le; omega), hr⟩
  · have hk0 : k = 0 := by omega
    simp only [hk, decide_false, List.any_eq_false]
    intro o ho hrel
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
    have := h.after l rfl i hi (by omega)
    rw [this] at hrel
    exact Bool.false_ne_true hrel

/-- Appending outputs none of which is a DHCPRELEASE for the releasing
address keeps the count's meaning. -/
theorem ReleaseAhead.append {k : Nat} {r : Option DhcpEngineSpec.Lease}
    {os ys : List DhcpEngineSpec.ClientOutput} (h : ReleaseAhead k r os)
    (hys : ∀ l, r = some l → ys.any (releaseFor l.configuration.address) = false) :
    ReleaseAhead k r (os ++ ys) where
  le := by have := h.le; simp; omega
  newest := fun hk => by
    obtain ⟨l, hl, hr⟩ := h.newest hk
    refine ⟨l, hl, ?_⟩
    rw [List.getElem_append_left (by have := h.le; omega)]
    exact hr
  after := fun l hl i hi hki => by
    by_cases hio : i < os.length
    · rw [List.getElem_append_left hio]
      exact h.after l hl i hio hki
    · rw [List.getElem_append_right (by omega)]
      have hy := hys l hl
      rw [List.any_eq_false] at hy
      simp only [List.length_append] at hi
      simpa using hy _ (List.getElem_mem (by omega))

/-- Taking the oldest output lowers a count that is not 0 by one. -/
theorem ReleaseAhead.pop {k : Nat} {r : Option DhcpEngineSpec.Lease}
    {os : List DhcpEngineSpec.ClientOutput} (h : ReleaseAhead k r os) :
    ReleaseAhead (if 0 < k then k - 1 else k) r os.tail where
  le := by have := h.le; split <;> simp <;> omega
  newest := fun hk => by
    by_cases hk0 : 0 < k
    · simp only [hk0, ↓reduceIte] at hk ⊢
      obtain ⟨l, hl, hr⟩ := h.newest hk0
      refine ⟨l, hl, ?_⟩
      cases os with
      | nil => have := h.le; simp at this; omega
      | cons x rest =>
        simp only [List.tail_cons]
        obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
        have hr' : releaseFor l.configuration.address
            ((x :: rest)[j + 1]'(by have := h.le; simp only [List.length_cons] at this ⊢; omega)) = true := hr
        rw [List.getElem_cons_succ] at hr'
        exact hr'
    · simp [hk0] at hk
  after := fun l hl i hi hki => by
    cases os with
    | nil => simp at hi
    | cons x rest =>
      simp only [List.tail_cons] at hi ⊢
      have hki' : k ≤ i + 1 := by
        by_cases hk0 : 0 < k
        · simp only [hk0, ↓reduceIte] at hki; omega
        · simp only [hk0, ↓reduceIte] at hki; omega
      have := h.after l hl (i + 1) (by simp only [List.length_cons]; omega) hki'
      rw [List.getElem_cons_succ] at this
      exact this

/-- A release: the queue gets its DHCPRELEASE for the released lease `l`,
then outputs `ys` none of which is a DHCPRELEASE for `l`'s address; the
count becomes the length up to the DHCPRELEASE. -/
theorem ReleaseAhead.release {os ys : List DhcpEngineSpec.ClientOutput}
    {l : DhcpEngineSpec.Lease} {x : DhcpEngineSpec.ClientOutput}
    (hx : releaseFor l.configuration.address x = true)
    (hys : ys.any (releaseFor l.configuration.address) = false) :
    ReleaseAhead (os ++ [x]).length (some l) (os ++ [x] ++ ys) where
  le := by simp
  newest := fun _ => ⟨l, rfl, by
    rw [List.getElem_append_left (by simp)]
    simpa using hx⟩
  after := fun l' hl' i hi hki => by
    cases hl'
    rw [List.getElem_append_right (by simpa using hki)]
    rw [List.any_eq_false] at hys
    simpa using hys _ (List.getElem_mem _)

section Client

variable {B : Type} {OFFERS OUT : Usize} {inst : core.convert.AsRef B (Slice U8)}
  {cl : core.clone.Clone B} {msg : Received B → DhcpEngineSpec.Message}
  {c : DhcpEngineSpec.ClientConfig}

theorem configuration_address (fb : List DhcpEngineSpec.Parameter) (x : Configuration B) :
    (configuration msg fb x).address = w32 x.address := by
  unfold configuration
  cases x.source <;> rfl

/-- `Client::addresses`, slot by slot: `bound` is the bound lease's
address, and `releasing` is the releasing lease's address exactly while
its DHCPRELEASE is queued and the lease has not expired (the two parts of
`ClientState.addresses`, RFC 2131 sections 4.4.5 and 4.4.6). -/
theorem addresses_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hk : ReleaseAhead s.release_ahead.val a.releasing a.outputs) :
    ∃ x, Client.addresses inst cl s = ok x ∧
      x.bound.map w32 = a.lease.map (·.configuration.address) ∧
      x.releasing.map w32 = (a.releasing.filter fun l =>
        DhcpEngineSpec.releaseQueued a l.configuration.address &&
          !DhcpEngineSpec.reached a.now l.expires).map (·.configuration.address) := by
  obtain ⟨xs, -, rfl⟩ := h.queue
  unfold Client.addresses Client.address
  cases hr : s.releasing with
  | none =>
    cases hl : s.lease <;> simp [view, hl, hr, lease, configuration_address]
  | some l =>
    have hq := queued_iff (by simpa [view, hr] using hk)
    simp only [lease, configuration_address] at hq
    have hgt : s.release_ahead > 0#usize ↔ 0 < s.release_ahead.val := by
      constructor <;> intro hh <;> scalar_tac
    by_cases hre : DhcpEngineSpec.reached s.now.val (l.expires.map (·.val)) = true <;>
      by_cases hk0 : 0 < s.release_ahead.val <;>
      cases hl : s.lease <;>
      simp [view, hl, hr, lease, configuration_address, reached_spec, hgt, hre, Option.filter,
        releaseQueued_eq, hq, hk0]

/-- `Client::addresses` is `ClientState.addresses`: the bound address,
then the releasing one (a corollary of `addresses_spec`). -/
theorem addresses_list_spec {s : Client B OFFERS OUT} {a : DhcpEngineSpec.ClientState}
    (h : Related msg c s a) (hk : ReleaseAhead s.release_ahead.val a.releasing a.outputs) :
    ∃ x, Client.addresses inst cl s = ok x ∧
      (x.bound.toList ++ x.releasing.toList).map w32 = a.addresses := by
  obtain ⟨x, hx, hb, hr⟩ := addresses_spec (inst := inst) (cl := cl) h hk
  refine ⟨x, hx, ?_⟩
  unfold DhcpEngineSpec.ClientState.addresses
  have ht : ∀ {α β : Type} (f : α → β) (o : Option α), o.toList.map f = (o.map f).toList := by
    intro α β f o; cases o <;> rfl
  rw [List.map_append, List.map_append, ht, ht, hb, hr, ht, ht]

end Client

end DhcpClient

#print axioms DhcpClient.queued_iff
#print axioms DhcpClient.ReleaseAhead.append
#print axioms DhcpClient.ReleaseAhead.pop
#print axioms DhcpClient.ReleaseAhead.release
#print axioms DhcpClient.addresses_spec
#print axioms DhcpClient.addresses_list_spec
