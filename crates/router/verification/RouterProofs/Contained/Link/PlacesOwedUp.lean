import RouterProofs.Contained.Link.PlacesState
import RouterProofs.Contained.Link.PlacesCreditArrive
import RouterProofs.Contained.Link.PlacesEthTimers
import RouterProofs.Contained.Link.PlacesEthSlots
import RouterProofs.Contained.Link.PlacesEthEmit
import RouterProofs.Contained.Link.PlacesEthArrive
import RouterProofs.Contained.Link.PlacesLinkHeader
import RouterProofs.Contained.Link.PlacesLookupInTime
import RouterProofs.Top.GluePlacesNdCore
import LinkLayer.Effect.Destination
import LinkLayer.Effect.Wrap
import LinkLayer.Effect.Discovery.Resolve6Now
import LinkLayer.Effect.Resolve4

/-! # Upward resolution-failure invariants on `Places`

Defines `PlacesOwedUpInv` (backing every queued `.Unreachable4` and
`.Unreachable` notice in `l.owed_up` by a finished lookup in `v.lookups` and
ruling out resolved/broadcast/multicast destinations) together with
`LinkUpClean` and `LinkUpCleanPoll`, and proves preservation across all
concrete `Places` link operations except `pull` (handled in `PlacesEthPull`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv PlacesArenas)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Concrete `OwedUpNoUnreach`, `PlacesOwedUpInv`, and `LinkUpClean` -/

/-- Concrete specialization of `OwedUpNoUnreach` for `PLink`. -/
theorem owedUpNoUnreach_iff {l : PLink} :
    OwedUpNoUnreach placesMem l ↔
      ∀ k < l.owed_up_len.val, ∀ item,
        l.owed_up.val[(l.owed_up_start.val + k) % 32]? = some item →
        match item with
        | .Unreachable4 _ | .Unreachable _ => False
        | _ => True := by
  constructor
  · intro h k hk item hget
    have h1 := h l.owed_up.to_slice (LinkLayerState.array_as_ref_eq l.owed_up) k hk item
    exact h1 (by simpa [Array.val_to_slice, Slice.length, l.owed_up.property] using hget)
  · intro h ring hring k hk item hget
    change Array.Insts.CoreConvertAsRefSlice.as_ref l.owed_up = ok ring at hring
    rw [LinkLayerState.array_as_ref_eq] at hring; obtain rfl := Library.ok_inj hring
    exact h k hk item (by simpa [Array.val_to_slice, Slice.length, l.owed_up.property] using hget)

theorem owedUpNoUnreach_of_len_zero {l : PLink} (hz : l.owed_up_len = 0#usize) :
    OwedUpNoUnreach placesMem l :=
  owedUpNoUnreach_iff.mpr fun k hk => by rw [hz] at hk; exact absurd hk (by scalar_tac)

/-- Mode controlling the secondary justification for queued `.NoSource` notices:
- `.normal`: backed by a lookup or present as a live resolved neighbor in `nd.cache`,
- `.backed`: backed by a lookup unconditionally (during `poll_loop1`),
- `.snapshot ks`: backed by a lookup or present in the frozen `known6` snapshot `ks`
  captured at the start of `Router::run_timers`. -/
inductive NoSourceMode where
  | normal
  | backed
  | snapshot (ks : List U128)

/-- Every queued IPv4/IPv6 resolution-timeout failure in `l.owed_up` is backed
by a finished lookup in `v.lookups` (asked at least one second ago) and has no
currently resolved, broadcast, or multicast destination in `l`. -/
def PlacesOwedUpInvWith (mode : NoSourceMode) {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop :=
  ∀ k < l.owed_up_len.val, ∀ item,
    l.owed_up.val[(l.owed_up_start.val + k) % 32]? = some item →
    match item with
    | .Unreachable4 addr =>
        (∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U32.to_be_bytes addr).val) ∧
          lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∧
        Link.broadcast_hop4 placesMem l addr = ok false ∧
        ((core.num.U32.to_be_bytes addr).val.getD 0 0#u8).val / 16 ≠ 14 ∧
        (∀ n ∈ l.neighbours.val, n.address = addr → n.kept = .Empty)
    | .Unreachable addr =>
        (∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes addr).val) ∧
          lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∧
        addr ≠ 0#u128 ∧
        (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8 ∧
        (∀ n ∈ l.nd.cache.val, n.address = addr → n.failed = true)
    | .NoSource addr =>
        (((∃ pkt ∈ v.held, pkt.Asked (p, (core.num.U128.to_be_bytes addr).val)) →
          ∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes addr).val)) ∨
         match mode with
         | .normal => ∃ n ∈ l.nd.cache.val, n.address = addr ∧ n.failed = false ∧ n.entry.reach ≠ .Incomplete
         | .backed => False
         | .snapshot ks => addr ∈ ks) ∧
        addr ≠ 0#u128 ∧
        (core.num.U128.to_be_bytes addr).val.getD 0 0#u8 ≠ 255#u8
    | _ => True

abbrev PlacesOwedUpInv {R : Type} (p : Nat) (v : View R) (l : PLink) : Prop :=
  PlacesOwedUpInvWith .normal p v l

/-- No queued `.NoSource` notice can lose its resolved cache row to timers at `ms`,
and any queued `.NoSource` notice implies no usable own IPv6 source and no due DAD
completion at `min ms (U64.max - 1)`. -/
def NoDueForgetNoSource (ms : Nat) (l : PLink) : Prop :=
  ∀ k < l.owed_up_len.val, ∀ addr,
    l.owed_up.val[(l.owed_up_start.val + k) % 32]? = some (.NoSource addr) →
    addr ≠ 0#u128 ∧
    nd.Nd.assigned_source placesMem l.nd = ok 0#u128 ∧
    (∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o → o.state = .Tentative →
      min ms (U64.max - 1) < o.deadline.val ∨
      o.dad.sent.val ≠ 1 ∨
      min ms (U64.max - 1) < o.last.val + l.nd.retrans_ms.val) ∧
    ∀ n ∈ l.nd.cache.val, n.address = addr → n.failed = false → n.entry.reach ≠ .Incomplete →
      n.want_ns = .Nothing ∧ n.entry.reach ≠ .Probe ∧
      (n.entry.reach = .Delay → ms < n.deadline.val)

/-- No pending IPv6 cache row (`Incomplete`, not failed) is due to expire or
trigger `unsendable6` while waiting on a tentative own address at `ms`. -/
def NoDueUnsendable6 (ms : Nat) (l : PLink) : Prop :=
  (∀ j < l.nd.own_len.val, ∀ o, l.nd.own.val[j]? = some o → o.address ≠ 0#u128) →
  nd.Nd.assigned_source placesMem l.nd = ok 0#u128 →
  nd.Nd.has_tentative placesMem l.nd = ok true →
  ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach = .Incomplete →
    (n.want_ns = .Nothing → ms < n.deadline.val) ∧
    (n.want_ns ≠ .Nothing →
      ms < LinkLayerState.unsendableBaseVal n + LinkLayerState.unsendableWaitVal l.nd.retrans_ms.val ∨
      (∃ f, n.ns_spaced_from = .At f ∧ ms < f.val + l.nd.retrans_ms.val))

/-- No queued `.NoSource` notice has a non-failed entry in `l.nd.cache`. -/
def NoSourceNotInCache (l : PLink) : Prop :=
  ∀ k < l.owed_up_len.val, ∀ addr,
    l.owed_up.val[(l.owed_up_start.val + k) % 32]? = some (.NoSource addr) →
    addr ≠ 0#u128 ∧ ∀ n ∈ l.nd.cache.val, n.address = addr → n.failed = true

/-- Mode-dependent link guard threaded through send/prepare paths. -/
def SendGuardOfMode (mode : NoSourceMode) (ms : Nat) (l : PLink) : Prop :=
  match mode with
  | .normal => NoDueForgetNoSource ms l
  | .backed | .snapshot _ => NoSourceNotInCache l ∧ NoDueForgetNoSource ms l

theorem noDueForgetNoSource_of_len_zero {ms : Nat} {l : PLink} (hz : l.owed_up_len = 0#usize) :
    NoDueForgetNoSource ms l :=
  fun k hk => by rw [hz] at hk; exact absurd hk (by scalar_tac)

theorem noSourceNotInCache_of_len_zero {l : PLink} (hz : l.owed_up_len = 0#usize) :
    NoSourceNotInCache l :=
  fun k hk => by rw [hz] at hk; exact absurd hk (by scalar_tac)

theorem sendGuardOfMode_of_len_zero {mode : NoSourceMode} {ms : Nat} {l : PLink}
    (hz : l.owed_up_len = 0#usize) : SendGuardOfMode mode ms l := by
  cases mode with
  | normal => exact noDueForgetNoSource_of_len_zero hz
  | backed | snapshot _ => exact ⟨noSourceNotInCache_of_len_zero hz, noDueForgetNoSource_of_len_zero hz⟩

theorem placesOwedUpInvWith_backed_to_normal {R : Type} {p : Nat} {v : View R} {l : PLink}
    (h : PlacesOwedUpInvWith .backed p v l) : PlacesOwedUpInv p v l := by
  intro k hk item hget
  have h1 := h k hk item hget
  cases item with
  | NoSource addr => exact ⟨h1.1.elim Or.inl False.elim, h1.2⟩
  | Unreachable4 _ | Unreachable _ | Address _ | Parameters _ | GivenUp _ => exact h1

theorem placesOwedUpInvWith_normal_to_snapshot {R : Type} {p : Nat} {v : View R} {l : PLink}
    {ks : List U128}
    (h : PlacesOwedUpInv p v l)
    (hmem : ∀ n ∈ l.nd.cache.val, n.address ≠ 0#u128 → n.failed = false → n.entry.reach ≠ .Incomplete → n.address ∈ ks) :
    PlacesOwedUpInvWith (.snapshot ks) p v l := by
  intro k hk item hget
  have h1 := h k hk item hget
  cases item with
  | NoSource addr =>
    refine ⟨h1.1.elim Or.inl (fun ⟨n, hn, hna, hnf, hnr⟩ => Or.inr (hna ▸ hmem n hn (hna.symm ▸ h1.2.1) hnf hnr)), h1.2⟩
  | Unreachable4 _ | Unreachable _ | Address _ | Parameters _ | GivenUp _ => exact h1

/-- No queued upward link notice in `l.owed_up` is an IPv4 resolution timeout. -/
def NoUnreach4 (l : PLink) : Prop :=
  ∀ k < l.owed_up_len.val, ∀ a,
    l.owed_up.val[(l.owed_up_start.val + k) % 32]? ≠ some (.Unreachable4 a)

theorem noUnreach4_of_noUnreach {l : PLink} (h : OwedUpNoUnreach placesMem l) : NoUnreach4 l :=
  fun k hk a hg => owedUpNoUnreach_iff.mp h k hk (.Unreachable4 a) hg

/-- No pending IPv4 ARP row in `l.neighbours` is due to time out at `ms`. -/
def NoDueFailV4 (ms : Nat) (l : PLink) : Prop :=
  (l.addresses_len = 0#usize ∧ ms < l.arp_due.val) ∨
  ∀ n ∈ l.neighbours.val, LinkEffect.isPending n.kept = true →
    n.sent = ARP_ATTEMPTS → ∃ t, n.asked = .At t ∧ ms < t.val + 1000

/-- Link-level invariant held between `poll_loop0` and the end of `Router.poll`:
no queued resolution-timeout failures, no IPv6 `Incomplete` row due for timeout
at `ms`, no IPv4 pending row due for timeout at `ms`, no queued `.NoSource`
notice whose resolved cache entry could be forgotten at `ms`, and no pending
IPv6 row due to end under `unsendable6` while waiting on a tentative address. -/
def LinkUpCleanPoll (ms : Nat) (l : PLink) : Prop :=
  OwedUpNoUnreach placesMem l ∧ NoDueFailV6 placesMem ms l ∧ NoDueFailV4 ms l ∧
    NoDueForgetNoSource ms l ∧ NoDueUnsendable6 ms l

theorem placesOwedUpInv_of_len_zero {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {l : PLink}
    (hz : l.owed_up_len = 0#usize) : PlacesOwedUpInvWith mode p v l :=
  fun k hk => by rw [hz] at hk; exact absurd hk (by scalar_tac)

private theorem mem_lookups_of_portViewEq_local {R : Type} {p : Nat} {v1 v2 : View R} {lk : Lookup}
    (heq : PortViewEq p v1 v2) (hlk : lk ∈ v1.lookups) (hp : lk.hop.1 = p) : lk ∈ v2.lookups := by
  have h1 : lk ∈ v1.lookups.filter (fun x => decide (x.hop.1 = p)) :=
    List.mem_filter.mpr ⟨hlk, decide_eq_true hp⟩
  rw [heq.lookups_eq] at h1
  exact (List.mem_filter.mp h1).1

theorem placesOwedUpInv_frame {mode : NoSourceMode} {R : Type} {p : Nat} {v1 v2 : View R} {l : PLink}
    (h : PlacesOwedUpInvWith mode p v1 l) (heq : PortViewEq p v1 v2) : PlacesOwedUpInvWith mode p v2 l := by
  intro k hk item hget
  have h1 := h k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, hbh, hmc, hemp⟩ := h1
    exact ⟨⟨lk, mem_lookups_of_portViewEq_local heq hlk (congrArg Prod.fst hhop), hhop, hleft, heq.ms_eq ▸ hlast⟩,
      hbh, hmc, hemp⟩
  | Unreachable addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, ha0, hmc, hf⟩ := h1
    exact ⟨⟨lk, mem_lookups_of_portViewEq_local heq hlk (congrArg Prod.fst hhop), hhop, hleft, heq.ms_eq ▸ hlast⟩,
      ha0, hmc, hf⟩
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    refine ⟨hor.elim (fun himp => Or.inl fun hpkt => (heq.asked_backed _ hpkt).elim
      (fun hpkt1 => let ⟨lk, hlk, hhop⟩ := himp hpkt1
        ⟨lk, mem_lookups_of_portViewEq_local heq hlk (congrArg Prod.fst hhop), hhop⟩) id) Or.inr,
      ha0, hmc⟩
  | Address _ | Parameters _ | GivenUp _ => trivial

theorem placesOwedUpInv_at {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {l : PLink}
    (now : Instant) (h : PlacesOwedUpInvWith mode p v l) : PlacesOwedUpInvWith mode p (v.at now) l := by
  have hms_le : v.ms ≤ (v.at now).ms := by
    unfold View.at View.ms msOf
    split
    · rename_i hlt
      exact Int.toNat_le_toNat (Int.ediv_le_ediv (by omega) (show v.now.micros.val ≤ now.micros.val by scalar_tac))
    · exact le_refl _
  have hlk_eq : (v.at now).lookups = v.lookups := by unfold View.at; split <;> rfl
  have hheld_eq : (v.at now).held = v.held := by unfold View.at; split <;> rfl
  intro k hk item hget
  have h1 := h k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, hbh, hmc, hemp⟩ := h1
    exact ⟨⟨lk, hlk_eq ▸ hlk, hhop, hleft, le_trans hlast hms_le⟩, hbh, hmc, hemp⟩
  | Unreachable addr =>
    obtain ⟨⟨lk, hlk, hhop, hleft, hlast⟩, ha0, hmc, hf⟩ := h1
    exact ⟨⟨lk, hlk_eq ▸ hlk, hhop, hleft, le_trans hlast hms_le⟩, ha0, hmc, hf⟩
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    exact ⟨hor.elim (fun himp => Or.inl fun hpkt => let ⟨lk, hlk, hhop⟩ := himp (hheld_eq ▸ hpkt); ⟨lk, hlk_eq ▸ hlk, hhop⟩) Or.inr,
      ha0, hmc⟩
  | Address _ | Parameters _ | GivenUp _ => trivial

theorem placesOwedUpInv_lookups_append {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {l : PLink}
    (lk : Lookup) (h : PlacesOwedUpInvWith mode p v l) :
    PlacesOwedUpInvWith mode p { v with lookups := v.lookups ++ [lk] } l := by
  intro k hk item hget
  have h1 := h k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨⟨lk0, hlk0, rest⟩, hbh, hmc, hemp⟩ := h1
    exact ⟨⟨lk0, List.mem_append_left _ hlk0, rest⟩, hbh, hmc, hemp⟩
  | Unreachable addr =>
    obtain ⟨⟨lk0, hlk0, rest⟩, ha0, hmc, hf⟩ := h1
    exact ⟨⟨lk0, List.mem_append_left _ hlk0, rest⟩, ha0, hmc, hf⟩
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    exact ⟨hor.elim (fun himp => Or.inl fun hpkt => let ⟨lk0, hlk0, hhop⟩ := himp hpkt; ⟨lk0, List.mem_append_left _ hlk0, hhop⟩) Or.inr,
      ha0, hmc⟩
  | Address _ | Parameters _ | GivenUp _ => trivial

theorem placesOwedUpInv_of_fields {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {l l' : PLink}
    (h : PlacesOwedUpInvWith mode p v l)
    (hou : l'.owed_up = l.owed_up) (host : l'.owed_up_start = l.owed_up_start)
    (holen : l'.owed_up_len = l.owed_up_len)
    (hnb : l'.neighbours = l.neighbours) (hbc : l'.ipv4_broadcasts = l.ipv4_broadcasts)
    (hbcl : l'.broadcasts_len = l.broadcasts_len) (hc : l'.nd.cache = l.nd.cache) :
    PlacesOwedUpInvWith mode p v l' := by
  intro k hk item hget
  rw [hou, host] at hget; rw [holen] at hk
  have h1 := h k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
    exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [hbc, hbcl]; exact hbh,
      hmc, by rw [hnb]; exact hemp⟩
  | Unreachable addr =>
    obtain ⟨hlk, ha0, hmc, hf⟩ := h1
    exact ⟨hlk, ha0, hmc, by rw [hc]; exact hf⟩
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
    cases mode with
    | normal => rw [hc]; exact hr
    | backed | snapshot _ => exact hr
  | Address _ | Parameters _ | GivenUp _ => trivial

/-! ## 2. Ring push and `owes_failure` helpers -/

theorem places_owe_up_non_unreach_preserves {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s)
    (hnot : match item with | .Unreachable4 _ | .Unreachable _ | .NoSource _ => False | _ => True)
    (howe : Link.owe_up placesMem s item = ok (b, s')) :
    (OwedUpNoUnreach placesMem s → OwedUpNoUnreach placesMem s') ∧
    (∀ {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R},
      PlacesOwedUpInvWith mode p v s → PlacesOwedUpInvWith mode p v s') := by
  cases (LinkEffect.owe_up_effect placesMem s item b s').mp howe with
  | full _ => exact ⟨id, id⟩
  | @queued cap place len ring ring' back hroom hcap hnext hread hwrite hcnt =>
    have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := by have h16 := hinv.upward_notices_eq; rw [h16] at hroom; scalar_tac
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hinv.owed_up_start_lt hlt32
    have hpeq : place = p0 := Library.ok_inj (hnext.symm.trans hp0)
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [hpeq, hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val := places_array_update_val s.owed_up hplt hread hwrite
    have hslot : ∀ k < len.val, ∀ x, (back ring').val[(s.owed_up_start.val + k) % 32]? = some x →
        (k < s.owed_up_len.val ∧ s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some x) ∨ x = item := by
      intro k hk x hg; rw [hring_val] at hg
      by_cases hke : k = s.owed_up_len.val
      · subst hke; rw [← hpm, List.getElem?_set_self (by rw [s.owed_up.property]; exact hplt)] at hg
        exact Or.inr (Option.some.inj hg).symm
      · have hne : (s.owed_up_start.val + k) % 32 ≠ place.val := by rw [hpm]; omega
        rw [List.getElem?_set_ne hne.symm] at hg; exact Or.inl ⟨by omega, hg⟩
    refine ⟨fun hnu => owedUpNoUnreach_iff.mpr fun k hk x hg => ?_, fun hou k hk x hg => ?_⟩
    · rcases hslot k hk x hg with ⟨hk0, hg0⟩ | rfl
      · exact owedUpNoUnreach_iff.mp hnu k hk0 x hg0
      · cases x with
        | Unreachable4 _ | Unreachable _ => exact False.elim hnot
        | NoSource _ | Address _ | Parameters _ | GivenUp _ => trivial
    · rcases hslot k hk x hg with ⟨hk0, hg0⟩ | rfl
      · exact hou k hk0 x hg0
      · cases x with
        | Unreachable4 _ | Unreachable _ | NoSource _ => exact False.elim hnot
        | Address _ | Parameters _ | GivenUp _ => trivial

private theorem places_owes_failure_false_loop {st len : Usize} {hop : fictionet_core.addresses.Address}
    {owed : Slice OwedUp} (hst : st.val < 32) (hlen32 : len.val ≤ 32) (hsz : owed.length = 32) :
    ∀ (m : Nat) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      Link.owes_failure_loop st len hop owed k = ok false →
      ∀ j, k.val ≤ j → j < len.val → ∀ x, owed.val[(st.val + j) % 32]? = some x →
        match hop, x with
        | .V4 a, .Unreachable4 f => f ≠ core.num.U32.from_be_bytes a
        | .V6 a, .Unreachable f | .V6 a, .NoSource f | .V6 a, .GivenUp f => f ≠ core.num.U128.from_be_bytes a
        | _, _ => True := by
  intro m; induction m with
  | zero => intro k _ _ _ j hj1 hj2; omega
  | succ m ih =>
    intro k hm hle hrun j hj1 hj2 x hgx
    have hlt : k < len := by scalar_tac
    rw [Link.owes_failure_loop.eq_1, ite_eq_left hlt] at hrun
    have hsl : Slice.len owed = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsz]; rfl)
    rw [hsl] at hrun; dsimp only at hrun
    obtain ⟨at_, hat, hatv⟩ := LinkLayerState.ring_at_spec st k 32#usize hst (by show k.val < 32; omega)
    have hatv' : at_.val = (st.val + k.val) % 32 := hatv
    rw [hat, Std.bind_ok] at hrun
    obtain ⟨ou, hou, houv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owed at_ (by omega))
    rw [hou, Std.bind_ok] at hrun
    obtain ⟨same, hsame, hrun⟩ := Library.bind_ok_inv hrun
    cases same with
    | true => simp only [↓reduceIte] at hrun; cases Library.ok_inj hrun
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hrun
      obtain ⟨k1, hk1, hrun⟩ := Library.bind_ok_inv hrun
      have hk1v : k1.val = k.val + 1 := by rw [Library.add_val hk1]; rfl
      by_cases hjk : j = k.val
      · subst hjk
        have hget_k : owed.val[(st.val + k.val) % 32]? = some ou := by
          rw [← hatv', List.getElem?_eq_getElem (by rw [← Slice.length, hsz]; omega), houv]
        rw [hget_k] at hgx; obtain rfl := Option.some.inj hgx
        cases hop with
        | V4 a =>
          cases ou with
          | Unreachable4 f =>
            simp only [lift, Std.bind_ok] at hsame
            exact of_decide_eq_false (Library.ok_inj hsame)
          | _ => trivial
        | V6 a =>
          cases ou with
          | Unreachable f | NoSource f | GivenUp f =>
            simp only [lift, Std.bind_ok] at hsame
            exact of_decide_eq_false (Library.ok_inj hsame)
          | _ => trivial
      · exact ih k1 (by omega) (by omega) hrun j (by omega) hj2 x hgx

theorem places_owes_failure_false_v4 {s : PLink} {a : Std.Array U8 4#usize}
    (hinv : PlacesLinkInv s) (hf : Link.owes_failure placesMem s (.V4 a) = ok false)
    {k : Nat} (hk : k < s.owed_up_len.val) {addr : U32}
    (hget : s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some (.Unreachable4 addr)) :
    addr ≠ core.num.U32.from_be_bytes a := by
  unfold Link.owes_failure at hf
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.owed_up) _ = ok false at hf
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hf
  exact places_owes_failure_false_loop hinv.owed_up_start_lt hinv.owed_up_len_le
    (by simp [Slice.length, Array.val_to_slice, s.owed_up.property])
    s.owed_up_len.val 0#usize (by scalar_tac) (Nat.zero_le _) hf k (Nat.zero_le _) hk
    (.Unreachable4 addr) (by simpa [Array.val_to_slice] using hget)

theorem places_owes_failure_false_v6 {s : PLink} {a : Std.Array U8 16#usize}
    (hinv : PlacesLinkInv s) (hf : Link.owes_failure placesMem s (.V6 a) = ok false)
    {k : Nat} (hk : k < s.owed_up_len.val) {addr : U128}
    (hget : s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some (.Unreachable addr)) :
    addr ≠ core.num.U128.from_be_bytes a := by
  unfold Link.owes_failure at hf
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.owed_up) _ = ok false at hf
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hf
  exact places_owes_failure_false_loop hinv.owed_up_start_lt hinv.owed_up_len_le
    (by simp [Slice.length, Array.val_to_slice, s.owed_up.property])
    s.owed_up_len.val 0#usize (by scalar_tac) (Nat.zero_le _) hf k (Nat.zero_le _) hk
    (.Unreachable addr) (by simpa [Array.val_to_slice] using hget)

theorem places_owes_failure_false_v6_noSource {s : PLink} {a : Std.Array U8 16#usize}
    (hinv : PlacesLinkInv s) (hf : Link.owes_failure placesMem s (.V6 a) = ok false)
    {k : Nat} (hk : k < s.owed_up_len.val) {addr : U128}
    (hget : s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some (.NoSource addr)) :
    addr ≠ core.num.U128.from_be_bytes a := by
  unfold Link.owes_failure at hf
  change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.owed_up) _ = ok false at hf
  rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at hf
  exact places_owes_failure_false_loop hinv.owed_up_start_lt hinv.owed_up_len_le
    (by simp [Slice.length, Array.val_to_slice, s.owed_up.property])
    s.owed_up_len.val 0#usize (by scalar_tac) (Nat.zero_le _) hf k (Nat.zero_le _) hk
    (.NoSource addr) (by simpa [Array.val_to_slice] using hget)

/-! ## 3. Preservation across `advance`, `deferred`, `unblocked`, `header`, `wrap` -/

theorem placesOwedUpInv_advance {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {s s' : PLink} {now : U64}
    (h : PlacesOwedUpInvWith mode p v s) (hrun : Link.advance placesMem s now = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  rw [LinkEffect.advance_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem placesOwedUpInv_deferred {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {s s' : PLink} {now : U64}
    (h : PlacesOwedUpInvWith mode p v s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem s now = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  rw [LinkEffect.deferred_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem placesOwedUpInv_unblocked {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {s s' : PLink}
    (h : PlacesOwedUpInvWith mode p v s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked placesMem s = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  rw [LinkEffect.unblocked_eq] at hrun; obtain rfl := Library.ok_inj hrun; exact h

theorem placesOwedUpInv_header {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R} {s s' : PLink}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (h : PlacesOwedUpInvWith mode p v s)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (ans, s')) :
    PlacesOwedUpInvWith mode p v s' := by
  have hfr := LinkEffect.header_frame placesMem hrun
  exact placesOwedUpInv_of_fields h (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])

/-! ## 4. Preservation across `forget6`, `give_up_place`, `pass_router`, `fail_resolution6` -/

theorem places_forget6_cache_frame {s s' : PLink} {place : Usize}
    (hp : place.val < 8) (hrun : discovery.Link.forget6 placesMem s place = ok s') :
    s' = { s with nd := { s.nd with cache := s'.nd.cache, ns_unheld := s'.nd.ns_unheld } } ∧
    s'.nd.cache.val = s.nd.cache.val.set place.val nd.NO_NEIGHBOUR6 := by
  unfold discovery.Link.forget6 at hrun
  obtain ⟨sl, hsl, hrun⟩ := Library.bind_ok_inv hrun
  change Array.Insts.CoreConvertAsRefSlice.as_ref s.nd.cache = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
  obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨s1, hnote, hrun⟩ := Library.bind_ok_inv hrun
  unfold discovery.Link.note_ns_evicted at hnote
  obtain ⟨u, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
  obtain ⟨⟨sl1, back⟩, hmut, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  obtain ⟨sl2, hupd, hrun⟩ := Library.bind_ok_inv hrun; obtain rfl := Library.ok_inj hrun
  exact ⟨rfl, places_array_update_val s.nd.cache hp hmut hupd⟩

theorem placesOwedUpInv_forget6 {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R}
    {s s' : PLink} {place : Usize}
    (hou : PlacesOwedUpInvWith mode p v s) (hp : place.val < 8)
    (hnot_live : mode = .normal → ∀ n, s.nd.cache.val[place.val]? = some n →
      n.failed = true ∨ n.entry.reach = .Incomplete ∨
      ∀ k < s.owed_up_len.val, s.owed_up.val[(s.owed_up_start.val + k) % 32]? ≠ some (.NoSource n.address))
    (hrun : discovery.Link.forget6 placesMem s place = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  obtain ⟨hfr, hcache⟩ := places_forget6_cache_frame hp hrun
  intro k hk item hget
  rw [show s'.owed_up = s.owed_up by rw [hfr], show s'.owed_up_start = s.owed_up_start by rw [hfr]] at hget
  rw [show s'.owed_up_len = s.owed_up_len by rw [hfr]] at hk
  have h1 := hou k hk item hget
  cases item with
  | Unreachable4 addr =>
    obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
    exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [show s'.ipv4_broadcasts = s.ipv4_broadcasts by rw [hfr], show s'.broadcasts_len = s.broadcasts_len by rw [hfr]]; exact hbh,
      hmc, by rw [show s'.neighbours = s.neighbours by rw [hfr]]; exact hemp⟩
  | Unreachable addr =>
    obtain ⟨hlk, ha0, hmc, hf⟩ := h1
    refine ⟨hlk, ha0, hmc, fun n hn hna => ?_⟩
    rw [hcache] at hn
    rcases List.mem_or_eq_of_mem_set hn with hm | rfl
    · exact hf n hm hna
    · exact absurd (by simp [LinkEffect.no_neighbour6_eq] at hna; exact hna.symm) ha0
  | NoSource addr =>
    obtain ⟨hor, ha0, hmc⟩ := h1
    refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
    cases mode with
    | backed | snapshot _ => exact hr
    | normal =>
      obtain ⟨n, hn, hna, hnf, hnr⟩ := hr
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      by_cases hjp : j = place.val
      · subst hjp
        have hgp := List.getElem?_eq_getElem hj
        rcases hnot_live rfl _ hgp with hft | hinc | hno
        · rw [hnf] at hft; cases hft
        · exact absurd hinc hnr
        · exact absurd (hna ▸ hget) (hno k hk)
      · exact ⟨s.nd.cache.val[j]'hj, by rw [hcache]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hjp), List.getElem?_eq_getElem hj]), hna, hnf, hnr⟩
  | Address _ | Parameters _ | GivenUp _ => trivial

theorem placesOwedUpInv_give_up_place {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R}
    {s s' : PLink} {evicted : nd.Neighbour6} {b : Bool}
    (hinv : PlacesLinkInv s) (hou : PlacesOwedUpInvWith mode p v s)
    (hrun : discovery.Link.give_up_place placesMem s evicted = ok (b, s')) :
    PlacesOwedUpInvWith mode p v s' := by
  cases (LinkEffect.give_up_place_effect placesMem s evicted b s').mp hrun with
  | idle _ => exact hou
  | resolving _ _ hcap hqu =>
    have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    obtain ⟨hst, hpush⟩ := places_queue_up_push_item hinv.owed_up_start_lt hcap32 hqu
    intro k hk item hget
    rcases hpush k hk item hget with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
    · have h1 := hou k hk0 item hg0
      cases item with
      | Unreachable4 addr =>
        obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
        exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢; rw [hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact hbh,
          hmc, by rw [hkq .neighbours (by decide)]; exact hemp⟩
      | Unreachable addr =>
        obtain ⟨hlk, ha0, hmc, hf⟩ := h1
        exact ⟨hlk, ha0, hmc, by rw [hkq .ndCache (by decide)]; exact hf⟩
      | NoSource addr =>
        obtain ⟨hor, ha0, hmc⟩ := h1
        refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
        cases mode with
        | normal => rw [hkq .ndCache (by decide)]; exact hr
        | backed | snapshot _ => exact hr
      | Address _ | Parameters _ | GivenUp _ => trivial
    · trivial

theorem places_remove_router_frame {s s' : PLink} {addr : U128}
    (hinv : PlacesLinkInv s) (hrun : discovery.Link.remove_router placesMem s addr = ok s') :
    PlacesLinkInv s' ∧
    s' = { s with nd := { s.nd with dests := s'.nd.dests, generation := s'.nd.generation } } := by
  obtain ⟨s0, h0, hi0, hfr0⟩ := Top.places_remove_router_ok s addr hinv
  obtain rfl := Library.ok_inj (hrun.symm.trans h0)
  exact ⟨hi0, hfr0⟩

theorem placesOwedUpInv_pass_router {mode : NoSourceMode} {R : Type} {p : Nat} {v : View R}
    {s s' : PLink} {router : U128} (hinv : PlacesLinkInv s) (hou : PlacesOwedUpInvWith mode p v s)
    (hrun : discovery.Link.pass_router placesMem s router = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  obtain rfl := Library.ok_inj (hrun.symm.trans (Top.places_pass_router_eq_self s router hinv))
  exact hou

theorem placesOwedUpInv_fail_resolution6 {mode : NoSourceMode} {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64} {address : U128}
    (h : PlacesLinkStateRel p set v s) (_heth : s.medium = .Ethernet) (hou : PlacesOwedUpInvWith mode p v s)
    (hground :
      (∃ lk ∈ v.lookups, lk.hop = (p, (core.num.U128.to_be_bytes address).val) ∧
        lk.left = 0 ∧ lk.last + 1000 ≤ v.ms) ∧
      address ≠ 0#u128 ∧
      (core.num.U128.to_be_bytes address).val.getD 0 0#u8 ≠ 255#u8)
    (hinc : ∀ r ∈ s.nd.cache.val, r.address = address → r.failed = false → r.entry.reach = .Incomplete)
    (hrun : discovery.Link.fail_resolution6 placesMem s now address = ok s') :
    PlacesOwedUpInvWith mode p v s' := by
  unfold discovery.Link.fail_resolution6 at hrun
  obtain ⟨at_, hplace, hrun⟩ := Library.bind_ok_inv hrun
  obtain ⟨cap, hcap, hrun⟩ := Library.bind_ok_inv hrun
  have hcap32 : cap = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq s))
  subst hcap32
  obtain ⟨⟨b, s1⟩, hqu, hrun⟩ := Library.bind_ok_inv hrun; simp only [Std.uncurry_apply_pair] at hrun
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun; obtain rfl := Library.ok_inj hrun
    cases (LinkEffect.queue_up_effect placesMem s _ 32#usize false s1).mp hqu with | full => exact hou
  | true =>
    simp only [↓reduceIte] at hrun
    obtain ⟨s2, hdrop, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨clen, hclen, hrun⟩ := Library.bind_ok_inv hrun
    rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
    obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hrun
    have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
    have hinv1 := Effect.Interface.places_queue_up_inv h.inv (by decide) hqu
    have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
    obtain ⟨hst1, hpush⟩ := places_queue_up_push_item h.inv.owed_up_start_lt rfl hqu
    have hinv2 : PlacesLinkInv s2 := (Top.places_drop_owed_na_to_inv hinv1 hdrop).1
    have hs3_ou : PlacesOwedUpInvWith mode p v s3 ∧ PlacesLinkInv s3 := by
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt] at hs3
        obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
        obtain ⟨⟨sl, back⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3
        change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (sl, back) at hmut
        rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3
        simp only [Std.uncurry_apply_pair] at hs3
        have hat8 : at_.val < 8 := hlt
        obtain ⟨_, hget2, hback⟩ := places_slice_index_mut_set s2.nd.cache himut { row with deadline := dl, failed := true }
        have hks := LinkEffect.schedule_keeps_parts placesMem hs3
        have hcache3 : s3.nd.cache.val = s.nd.cache.val.set at_.val { row with deadline := dl, failed := true } := by
          rw [hks.nd_cache, hback, hkdrop.nd_cache, hkq .ndCache (by decide)]
        have hget0 : s.nd.cache.val[at_.val]? = some row := by rw [← hkq .ndCache (by decide), ← hkdrop.nd_cache]; exact hget2
        obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hplace
        obtain ⟨_, hmap⟩ := hfound hat8
        rw [hget0] at hmap; have hra : row.address = address := Option.some.inj hmap
        have hinv3 : PlacesLinkInv s3 :=
          { addresses_len_le := by rw [hks.addresses_len]; exact hinv2.addresses_len_le
            broadcasts_len_le := by rw [hks.broadcasts_len]; exact hinv2.broadcasts_len_le
            broadcasts_cap_eq := by rw [hks.broadcasts_capacity]; exact hinv2.broadcasts_cap_eq
            neighbours_used_le := by rw [hks.neighbours_used]; exact hinv2.neighbours_used_le
            owed_start_lt := by rw [hks.owed_start]; exact hinv2.owed_start_lt
            owed_len_le := by rw [hks.owed_len]; exact hinv2.owed_len_le
            owed_up_start_lt := by rw [hks.owed_up_start]; exact hinv2.owed_up_start_lt
            owed_up_len_le := by rw [hks.owed_up_len]; exact hinv2.owed_up_len_le
            upward_notices_eq := by rw [hks.upward_notices]; exact hinv2.upward_notices_eq
            own_len_le := by rw [hks.nd_own_len]; exact hinv2.own_len_le
            dest_next_lt := by rw [hks.nd_dest_next]; exact hinv2.dest_next_lt
            router_next_lt := by rw [hks.nd_router_next]; exact hinv2.router_next_lt
            routers_empty := by rw [hks.nd_routers]; exact hinv2.routers_empty
            router_told_zero := by rw [hks.nd_router_told]; exact hinv2.router_told_zero
            retrans_pos := by rw [hks.nd_retrans_ms]; exact hinv2.retrans_pos
            unreachable_pos := by rw [hks.unreachable_ms]; exact hinv2.unreachable_pos
            device_mtu_min := by rw [hks.device_mtu]; exact hinv2.device_mtu_min
            device_mtu_max := by rw [hks.device_mtu]; exact hinv2.device_mtu_max
            random_ok := by rw [hks.nd_random]; exact hinv2.random_ok
            nonces_ok := by rw [hks.nd_nonces]; exact hinv2.nonces_ok }
        refine ⟨fun k hk item hget => ?_, hinv3⟩
        rw [hks.owed_up, hks.owed_up_start, hkdrop.owed_up, hkdrop.owed_up_start] at hget
        rw [hks.owed_up_len, hkdrop.owed_up_len] at hk
        rcases hpush k hk item hget with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
        · have h1 := hou k hk0 item hg0
          cases item with
          | Unreachable4 addr =>
            obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
            exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢
                           rw [hks.ipv4_broadcasts, hks.broadcasts_len, hkdrop.ipv4_broadcasts, hkdrop.broadcasts_len,
                             hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact hbh,
              hmc, by rw [hks.neighbours, hkdrop.neighbours, hkq .neighbours (by decide)]; exact hemp⟩
          | Unreachable addr =>
            obtain ⟨hlk, ha0, hmc, hf⟩ := h1
            refine ⟨hlk, ha0, hmc, fun n hn hna => ?_⟩
            rw [hcache3] at hn
            rcases List.mem_or_eq_of_mem_set hn with hm | rfl
            · exact hf n hm hna
            · rfl
          | NoSource addr =>
            obtain ⟨hor, ha0, hmc⟩ := h1
            refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
            cases mode with
            | backed | snapshot _ => exact hr
            | normal =>
              obtain ⟨n, hn, hna, hnf, hnr⟩ := hr
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
              by_cases hja : j = at_.val
              · subst hja
                have hreq : (s.nd.cache.val[at_.val]'hj) = row := Option.some.inj ((List.getElem?_eq_getElem hj).symm.trans hget0)
                exact absurd (hinc _ hn (by rw [hreq]; exact hra) hnf) hnr
              · exact ⟨s.nd.cache.val[j]'hj, by rw [hcache3]; exact List.mem_of_getElem? (by rw [List.getElem?_set_ne (Ne.symm hja), List.getElem?_eq_getElem hj]), hna, hnf, hnr⟩
          | Address _ | Parameters _ | GivenUp _ => trivial
        · refine ⟨hground.1, hground.2.1, hground.2.2, fun n hn hna => ?_⟩
          obtain ⟨j, hj, hnj⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [s3.nd.cache.property] at hj; exact hj
          have hgj : (s.nd.cache.val.set at_.val { row with deadline := dl, failed := true })[j]? = some n := by
            rw [← hcache3, ← hnj]; exact List.getElem?_eq_getElem hj
          by_cases hja : j = at_.val
          · rw [hja, List.getElem?_set_self (by rw [s.nd.cache.property]; exact hat8)] at hgj
            obtain rfl := Option.some.inj hgj; rfl
          · rw [List.getElem?_set_ne (Ne.symm hja)] at hgj
            exact absurd (hna.trans hra.symm)
              (h.extra.cache_nodup j at_.val hj8 hat8 hja _ _ hgj hget0 (hna.symm ▸ hground.2.1))
      · rw [ite_eq_right hlt] at hs3; obtain rfl := Library.ok_inj hs3
        have hskip := (Top.places_nd_place_spec hplace).2.2 hground.2.1
        have hat8 : at_.val = 8 := by have := (Top.places_nd_place_spec hplace).1; scalar_tac
        refine ⟨fun k hk item hget => ?_, hinv2⟩
        rw [hkdrop.owed_up, hkdrop.owed_up_start] at hget; rw [hkdrop.owed_up_len] at hk
        rcases hpush k hk item hget with ⟨hk0, hg0⟩ | ⟨_, _, rfl⟩
        · have h1 := hou k hk0 item hg0
          cases item with
          | Unreachable4 addr =>
            obtain ⟨hlk, hbh, hmc, hemp⟩ := h1
            exact ⟨hlk, by unfold Link.broadcast_hop4 Link.broadcast4 at hbh ⊢
                           rw [hkdrop.ipv4_broadcasts, hkdrop.broadcasts_len, hkq .ipv4Broadcasts (by decide), hkq .broadcastsLen (by decide)]; exact hbh,
              hmc, by rw [hkdrop.neighbours, hkq .neighbours (by decide)]; exact hemp⟩
          | Unreachable addr =>
            obtain ⟨hlk, ha0, hmc, hf⟩ := h1
            exact ⟨hlk, ha0, hmc, by rw [hkdrop.nd_cache, hkq .ndCache (by decide)]; exact hf⟩
          | NoSource addr =>
            obtain ⟨hor, ha0, hmc⟩ := h1
            refine ⟨hor.elim Or.inl (fun hr => Or.inr ?_), ha0, hmc⟩
            cases mode with
            | normal => rw [hkdrop.nd_cache, hkq .ndCache (by decide)]; exact hr
            | backed | snapshot _ => exact hr
          | Address _ | Parameters _ | GivenUp _ => trivial
        · refine ⟨hground.1, hground.2.1, hground.2.2, fun n hn hna => ?_⟩
          rw [hkdrop.nd_cache, hkq .ndCache (by decide)] at hn
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
          have hj8 : j < 8 := by rw [s.nd.cache.property] at hj; exact hj
          exact absurd hna (hskip j (by omega) _ (List.getElem?_eq_getElem hj))
    exact placesOwedUpInv_pass_router hs3_ou.2 hs3_ou.1 hpass

/-! ## Shared preservation combinators for `prepare`, `emit`, and `want` -/

theorem places_prepare_pres {P : PLink → Prop} {s s' : PLink} {now : U64} {o}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hP : P s)
    (hfields : ∀ {a b : PLink}, P a →
      b.owed_up = a.owed_up → b.owed_up_start = a.owed_up_start → b.owed_up_len = a.owed_up_len →
      b.neighbours = a.neighbours → b.addresses_len = a.addresses_len →
      b.ipv4_broadcasts = a.ipv4_broadcasts → b.broadcasts_len = a.broadcasts_len →
      b.nd = a.nd → P b)
    (htimers : ∀ {a b : PLink} {t : U64}, PlacesLinkInv a → Top.ExtraSettleInv a → P a →
      t = LinkEffect.advancedNow s.now now →
      discovery.Link.timers placesMem a t = ok b → P b)
    (hfail_arp : ∀ {a b : PLink} {t : U64}, PlacesLinkInv a → P a →
      Link.fail_due_arp placesMem a t = ok b → P b)
    (hprep : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare placesMem s now = ok (o, s')) :
    P s' := by
  have hsettle : ∀ {s1 s2 s3 : PLink}, LinkEffect.PrepareSettle placesMem s now s1 s2 s3 →
      PlacesLinkInv s3 ∧ Top.ExtraSettleInv s3 ∧ s3.now = LinkEffect.advancedNow s.now now ∧ P s3 := by
    intro s1 s2 s3 ps
    have hs1_eq : s1 = LinkEffect.advancedLink s now := Library.ok_inj (ps.advance.symm.trans (LinkEffect.advance_eq placesMem s now))
    subst hs1_eq
    have hi1 := Effect.Interface.places_advance_inv hinv ps.advance
    have hx1 := Top.places_advance_extra_inv hextra ps.advance
    have hP1 : P (LinkEffect.advancedLink s now) := hfields hP rfl rfl rfl rfl rfl rfl rfl rfl
    have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ s2.now = LinkEffect.advancedNow s.now now ∧ P s2 := by
      cases ps.timers with
      | early _ => exact ⟨hi1, hx1, rfl, hP1⟩
      | due _ htim =>
        exact ⟨(Top.places_timers_inv hi1 htim).1, (Top.places_timers_extra_inv hi1 hx1 htim).1,
          (Top.places_timers_inv hi1 htim).2, htimers hi1 hx1 hP1 rfl htim⟩
    cases ps.prune with
    | empty _ => exact h2
    | owed _ hpr =>
      rw [LinkEffect.prune_owed_eq] at hpr
      obtain ⟨st, hst, hexp⟩ := Library.bind_ok_inv hpr
      have hst' : PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.now = LinkEffect.advancedNow s.now now ∧ P st := by
        split at hst
        · exact ⟨(Top.places_timers_inv h2.1 hst).1, (Top.places_timers_extra_inv h2.1 h2.2.1 hst).1,
            (Top.places_timers_inv h2.1 hst).2.trans h2.2.2.1, htimers h2.1 h2.2.1 h2.2.2.2 rfl hst⟩
        · obtain rfl := Library.ok_inj hst; exact h2
      have hke := LinkEffect.expire_anycast_owed_keeps_parts placesMem hexp
      exact ⟨(Top.places_expire_anycast_owed_inv hst'.1 hexp).1,
        (Top.places_expire_anycast_owed_extra_inv hst'.2.1 hexp).1,
        hke.now.trans hst'.2.2.1,
        hfields hst'.2.2.2 hke.owed_up hke.owed_up_start hke.owed_up_len hke.neighbours
          hke.addresses_len hke.ipv4_broadcasts hke.broadcasts_len hke.nd⟩
  have harp : ∀ {t l : PLink} {o'}, PlacesLinkInv t → P t →
      LinkEffect.PrepareArp placesMem t.now t o' l → P l := by
    intro t l o' ht h0 ha
    cases ha with
    | quiet _ => exact h0
    | request _ hreq =>
      cases (LinkEffect.request_header_effect placesMem t o' l).mp hreq with
      | early _ => exact h0
      | scanned _ hfail hscan =>
        have hA := hfail_arp ht h0 hfail; have hfr := hscan.frame
        exact hfields hA (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
  cases (LinkEffect.prepare_effect placesMem s now o s').mp hprep with
  | owed ps _ _ _ _ _ | nd ps _ _ _ _ _ => exact (hsettle ps).2.2.2
  | held ps _ hh =>
    have hs3 := (hsettle ps).2.2.2
    cases hh <;> exact hfields hs3 rfl rfl rfl rfl rfl rfl rfl rfl
  | @due s1 _ s3 _ _ d _ ps _ _ _ _ _ _ ha =>
    obtain ⟨hi3, _, hn3, h3⟩ := hsettle ps
    have hn1 : s1.now = LinkEffect.advancedNow s.now now := by
      have hadv := ps.advance; rw [LinkEffect.advance_eq] at hadv; rw [← Library.ok_inj hadv]; rfl
    have ha' : LinkEffect.PrepareArp placesMem ({ s3 with due := d } : PLink).now { s3 with due := d } o s' := by
      rw [hn1, ← hn3] at ha; exact ha
    exact harp (Top.placesLinkInv_copy (s' := { s3 with due := d }) hi3) (hfields h3 rfl rfl rfl rfl rfl rfl rfl rfl) ha'
  | @idle s1 _ s3 _ _ ps _ _ _ ha =>
    obtain ⟨hi3, _, hn3, h3⟩ := hsettle ps
    have hn1 : s1.now = LinkEffect.advancedNow s.now now := by
      have hadv := ps.advance; rw [LinkEffect.advance_eq] at hadv; rw [← Library.ok_inj hadv]; rfl
    rw [hn1, ← hn3] at ha; exact harp hi3 h3 ha

theorem places_emit_pres {P : PLink → Prop} {s s' : PLink} {now : U64} {out out' : Slice U8}
    (hP : P s)
    (hfields : ∀ {a b : PLink}, P a →
      b.owed_up = a.owed_up → b.owed_up_start = a.owed_up_start → b.owed_up_len = a.owed_up_len →
      b.neighbours = a.neighbours → b.addresses_len = a.addresses_len → b.arp_due = a.arp_due →
      b.ipv4_broadcasts = a.ipv4_broadcasts → b.broadcasts_len = a.broadcasts_len →
      b.nd.own = a.nd.own → b.nd.own_len = a.nd.own_len →
      b.nd.cache = a.nd.cache → b.nd.retrans_ms = a.nd.retrans_ms → P b)
    (hdad : ∀ {dad : Usize} {s2 : PLink} {out2 : Slice U8},
      dad < (LinkEffect.advancedLink s now).nd.own_len →
      discovery.Link.emit_dad placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now dad out = ok (s2, out2) → P s2)
    (hns : ∀ {ns : Usize} {s2 : PLink} {out2 : Slice U8},
      discovery.Link.ready_ns placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now = ok ns →
      ns < 8#usize →
      discovery.Link.emit_ns placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now ns out = ok (s2, out2) → P s2)
    (hwr : ∀ {s2 s3 : PLink} {out1 out2 : Slice U8}, P s2 → s2.now = (LinkEffect.advancedLink s now).now →
      Link.write_request placesMem s2 out1 = ok (s3, out2) → P s3)
    (hemit : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit placesMem s now out = ok (s', out')) :
    P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit at hemit
  obtain ⟨s1, hadv, hemit⟩ := Library.bind_ok_inv hemit
  rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
  have hP1 : P (LinkEffect.advancedLink s now) := hfields hP rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  by_cases h0 : (LinkEffect.advancedLink s now).owed_len = 0#usize
  · rw [ite_eq_left h0] at hemit
    obtain ⟨⟨sent, s2, _⟩, hwnd, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
    have h2 : P s2 ∧ s2.now = (LinkEffect.advancedLink s now).now := by
      unfold discovery.Link.write_nd_ready at hwnd
      obtain ⟨dad, _, hwnd⟩ := Library.bind_ok_inv hwnd
      by_cases hdad_lt : dad < (LinkEffect.advancedLink s now).nd.own_len
      · rw [ite_eq_left hdad_lt] at hwnd
        obtain ⟨⟨_, _⟩, hed, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
        obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
        exact ⟨hdad hdad_lt hed, (places_emit_dad_frame hed).1⟩
      · rw [ite_eq_right hdad_lt] at hwnd
        obtain ⟨ns, hns0, hwnd⟩ := Library.bind_ok_inv hwnd
        obtain ⟨clen, hclen, hwnd⟩ := Library.bind_ok_inv hwnd
        rw [Effect.Interface.places_cache_len_eq] at hclen; obtain rfl := Library.ok_inj hclen
        by_cases hns_lt : ns < 8#usize
        · rw [ite_eq_left hns_lt] at hwnd
          obtain ⟨⟨_, _⟩, hens, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
          obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
          exact ⟨hns hns0 hns_lt hens, (places_emit_ns_frame hens).1⟩
        · rw [ite_eq_right hns_lt] at hwnd
          obtain ⟨_, _, hwnd⟩ := Library.bind_ok_inv hwnd
          split at hwnd
          · obtain ⟨⟨_, _⟩, hers, hwnd⟩ := Library.bind_ok_inv hwnd; simp only [Std.uncurry_apply_pair] at hwnd
            obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd
            obtain ⟨e0, _, e1, e2, e3, e4, e5, e5b, e6, e7, e8, e9, e10, e11⟩ := places_emit_rs_frame hers
            exact ⟨hfields hP1 e1 e2 e3 e4 e5 e5b e6 e7 e8 e9 e10 e11, e0⟩
          · obtain ⟨_, rfl, _⟩ := Library.ok_triple_inj hwnd; exact ⟨hP1, rfl⟩
    cases sent with
    | true => simp only [↓reduceIte] at hemit; obtain ⟨rfl, _⟩ := Library.ok_pair_inj hemit; exact h2.1
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hemit; exact hwr h2.1 h2.2 hemit
  · rw [ite_eq_right h0] at hemit
    obtain ⟨⟨ow, s2⟩, hpop, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
    have hk := LinkEffect.pop_owed_keeps_parts placesMem hpop
    have hs'_eq : s' = s2 := by
      cases ow with
      | Arp _ => dsimp only at hemit; obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit; exact (Library.ok_pair_inj hemit).1.symm
      | Nd _ =>
        dsimp only at hemit; obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨⟨_, _⟩, _, hemit⟩ := Library.bind_ok_inv hemit; simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨_, _, hemit⟩ := Library.bind_ok_inv hemit; exact (Library.ok_pair_inj hemit).1.symm
    subst hs'_eq
    exact hfields hP1 hk.owed_up hk.owed_up_start hk.owed_up_len hk.neighbours hk.addresses_len hk.arp_due
      hk.ipv4_broadcasts hk.broadcasts_len (congrArg nd.Nd.own hk.nd) (congrArg nd.Nd.own_len hk.nd)
      (congrArg nd.Nd.cache hk.nd) (congrArg nd.Nd.retrans_ms hk.nd)

theorem places_want_pres {P : PLink → Prop} {s s' : PLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (hinv : PlacesLinkInv s) (hextra : Top.ExtraSettleInv s) (hP : P s)
    (hfields : ∀ {a b : PLink}, P a →
      b.owed_up = a.owed_up → b.owed_up_start = a.owed_up_start → b.owed_up_len = a.owed_up_len →
      b.nd = a.nd → P b)
    (hfail_arp : ∀ {a b : PLink} {t : U64}, PlacesLinkInv a → P a →
      Link.fail_due_arp placesMem a t = ok b → P b)
    (htimers : ∀ {a b : PLink} {t : U64}, PlacesLinkInv a → Top.ExtraSettleInv a → P a →
      t = LinkEffect.advancedNow s.now now →
      discovery.Link.timers placesMem a t = ok b → P b)
    (happly6 : ∀ {a b : PLink} {addr : U128} {len : Usize} {t : U64} {listed : Bool},
      PlacesLinkInv a → Top.ExtraSettleInv a → P a →
      a.now = LinkEffect.advancedNow s.now now → t = a.now →
      LinkEffect.Resolve6Wanted placesMem a addr len →
      discovery.Link.apply6 placesMem a t addr (some (LinkEffect.lookupEntry listed)) LinkEffect.lookupActions .No = ok b → P b)
    (hwant : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s') :
    P s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hwant
  cases hm : s.medium with
  | Ip =>
    rw [hm] at hwant; simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at hwant
    obtain rfl := Library.ok_inj hwant
    have hmeq : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    rw [hmeq]; exact hP
  | Ethernet =>
    rw [hm] at hwant; simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hwant
    obtain ⟨s1, hadv, hwant⟩ := Library.bind_ok_inv hwant
    have hmeq : { s with medium := .Ethernet } = s := by cases s; simp only at hm; subst hm; rfl
    rw [hmeq, LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    have hi1 := Effect.Interface.places_advance_inv hinv (LinkEffect.advance_eq placesMem s now)
    have hx1 := Top.places_advance_extra_inv hextra (LinkEffect.advance_eq placesMem s now)
    have hP1 : P (LinkEffect.advancedLink s now) := hfields hP rfl rfl rfl rfl
    cases hnh : req.next_hop with
    | V4 a =>
      rw [hnh] at hwant; simp only [lift, Std.bind_ok] at hwant
      have hdue : ∀ {s2 : PLink}, LinkEffect.Resolve4Due placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now s2 → P s2 := fun hd => by
        cases hd with
        | skip _ => exact hP1
        | fail _ hfail => exact hfail_arp hi1 hP1 hfail
      cases (LinkEffect.resolve4_effect placesMem _ _ (core.num.U32.from_be_bytes a) s').mp hwant with
      | group _ => exact hP1
      | failed _ _ hd | unaddressed _ _ _ hd | held _ _ _ _ _ _ _ hd => exact hdue hd
      | full _ _ _ _ _ _ _ _ _ hask hd =>
        have hka := places_ask_at_frame hask
        exact hfields (hdue hd) (by rw [hka]) (by rw [hka]) (by rw [hka]) (by rw [hka])
      | taken _ _ _ _ _ _ htail hd =>
        have h2 := hdue hd
        cases htail with
        | noCredit _ _ _ _ => exact h2
        | write _ _ _ _ hforg _ _ _ hask =>
          rw [LinkEffect.forget_neighbour_hint_eq] at hforg; obtain rfl := Library.ok_inj hforg
          have hka := places_ask_at_frame hask
          exact hfields h2 (by rw [hka]; rfl) (by rw [hka]; rfl) (by rw [hka]; rfl) (by rw [hka]; rfl)
    | V6 a =>
      rw [hnh] at hwant; simp only [lift, Std.bind_ok] at hwant
      unfold discovery.Link.resolve6 at hwant
      obtain ⟨_, _, hwant⟩ := Library.bind_ok_inv hwant; obtain ⟨_, _, hwant⟩ := Library.bind_ok_inv hwant
      split at hwant
      · obtain rfl := Library.ok_inj hwant; exact hP1
      · obtain ⟨s2, hs2, hwant⟩ := Library.bind_ok_inv hwant
        have h2 : PlacesLinkInv s2 ∧ Top.ExtraSettleInv s2 ∧ P s2 ∧ s2.now = LinkEffect.advancedNow s.now now := by
          split at hs2
          · exact ⟨(Top.places_timers_inv hi1 hs2).1, (Top.places_timers_extra_inv hi1 hx1 hs2).1,
              htimers hi1 hx1 hP1 rfl hs2, (Top.places_timers_inv hi1 hs2).2⟩
          · obtain rfl := Library.ok_inj hs2; exact ⟨hi1, hx1, hP1, rfl⟩
        cases (LinkEffect.resolve6_now_effect placesMem s2 _ (core.num.U128.from_be_bytes a) s').mp hwant with
        | stays _ => exact h2.2.2.1
        | asks hall _ _ _ _ happ => exact happly6 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2 h2.2.2.2.symm hall.wanted happ

end RouterProofs.Contained.Link
