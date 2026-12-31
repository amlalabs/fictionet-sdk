import RouterProofs.Contained.Link.PlacesOwedUpOps
import RouterProofs.Contained.Link.PlacesEthSlots
import RouterProofs.Contained.Link.PlacesEthPendingBase
import RouterProofs.Contained.Link.PlacesLinkSending6
import LinkLayer.Effect.DestinationForSend

/-! # `HopBacked` preservation across router `Places` link operations

Characterizes `Link.owes_failure` and `Link.resolving` on concrete router
`Places` links and proves that `HopBacked placesMem s hop` (`resolving = ok true`
or `owes_failure = ok true`) is preserved across `advance`, `deferred`, `header`,
`wrap`, `fail_due_arp`, `timers`, and `want`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. `Link.owes_failure` ring characterization and monotonicity -/

/-- Whether an `OwedUp` entry reports a resolution failure for `hop`. -/
def OwedUpMatches (hop : fictionet_core.addresses.Address) (x : OwedUp) : Prop :=
  match hop, x with
  | .V4 a, .Unreachable4 f => f = core.num.U32.from_be_bytes a
  | .V6 a, .Unreachable f | .V6 a, .NoSource f | .V6 a, .GivenUp f =>
      f = core.num.U128.from_be_bytes a
  | _, _ => False

private theorem owes_failure_loop_spec {st len : Usize} {hop : fictionet_core.addresses.Address}
    {owed : Slice OwedUp} (hst : st.val < 32) (hlen32 : len.val ≤ 32) (hsz : owed.length = 32) :
    ∀ (m : Nat) (k : Usize), len.val - k.val = m → k.val ≤ len.val →
      ∃ b, Link.owes_failure_loop st len hop owed k = ok b ∧
        (b = true ↔ ∃ j, k.val ≤ j ∧ j < len.val ∧ ∃ x,
          owed.val[(st.val + j) % 32]? = some x ∧ OwedUpMatches hop x) := by
  intro m; induction m with
  | zero =>
    intro k _ hle
    refine ⟨false, ?_, ?_⟩
    · rw [Link.owes_failure_loop.eq_1, ite_eq_right (by scalar_tac)]
    · constructor
      · intro h; cases h
      · rintro ⟨j, hj1, hj2, _⟩; omega
  | succ m ih =>
    intro k hm hle
    have hlt : k < len := by scalar_tac
    have hsl : Slice.len owed = 32#usize := UScalar.eq_of_val_eq (by rw [Slice.len_val, hsz]; rfl)
    obtain ⟨at_, hat, hatv⟩ := LinkLayerState.ring_at_spec st k 32#usize hst (by show k.val < 32; omega)
    have hatv' : at_.val = (st.val + k.val) % 32 := hatv
    obtain ⟨ou, hou, houv⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec owed at_ (by omega))
    have hget_k : owed.val[(st.val + k.val) % 32]? = some ou := by
      rw [← hatv', List.getElem?_eq_getElem (by rw [← Slice.length, hsz]; omega), houv]
    let same : Bool := match hop, ou with
      | .V4 a, .Unreachable4 failed => decide (failed = core.num.U32.from_be_bytes a)
      | .V6 a, .Unreachable failed => decide (failed = core.num.U128.from_be_bytes a)
      | .V6 a, .NoSource failed => decide (failed = core.num.U128.from_be_bytes a)
      | .V6 a, .GivenUp failed => decide (failed = core.num.U128.from_be_bytes a)
      | _, _ => false
    have hsame_iff : same = true ↔ OwedUpMatches hop ou := by
      cases hop <;> cases ou <;> simp [same, OwedUpMatches]
    have hstep : Link.owes_failure_loop st len hop owed k =
        (if same = true then ok true else do let k1 ← k + 1#usize; Link.owes_failure_loop st len hop owed k1) := by
      rw [Link.owes_failure_loop.eq_1, ite_eq_left hlt, hsl]; dsimp only
      rw [hat, Std.bind_ok, hou, Std.bind_ok]
      cases hop <;> cases ou <;> simp [same, lift, Std.bind_ok]
    cases hsame : same with
    | true =>
      refine ⟨true, ?_, ⟨fun _ => ⟨k.val, le_refl _, by omega, ou, hget_k, hsame_iff.mp hsame⟩, fun _ => rfl⟩⟩
      rw [hstep, hsame]; rfl
    | false =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec (Usize.add_spec (x := k) (y := 1#usize) (by scalar_tac))
      have hk1_eq : k1.val = k.val + 1 := by scalar_tac
      obtain ⟨b, hb, hbiff⟩ := ih k1 (by omega) (by omega)
      refine ⟨b, ?_, ?_⟩
      · rw [hstep, hsame, ite_eq_right Bool.false_ne_true, hk1, Std.bind_ok, hb]
      · rw [hbiff]; constructor
        · rintro ⟨j, hj1, hj2, x, hgx, hmx⟩; exact ⟨j, by omega, hj2, x, hgx, hmx⟩
        · rintro ⟨j, hj1, hj2, x, hgx, hmx⟩
          by_cases hjk : j = k.val
          · subst hjk; rw [hget_k] at hgx; obtain rfl := Option.some.inj hgx
            exact absurd (hsame_iff.mpr hmx) (by rw [hsame]; decide)
          · exact ⟨j, by omega, hj2, x, hgx, hmx⟩

theorem places_owes_failure_spec {s : PLink} (hinv : PlacesLinkInv s)
    (hop : fictionet_core.addresses.Address) :
    ∃ b, Link.owes_failure placesMem s hop = ok b ∧
      (b = true ↔ ∃ k < s.owed_up_len.val, ∃ x,
        s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some x ∧ OwedUpMatches hop x) := by
  obtain ⟨b, hb, hiff⟩ := owes_failure_loop_spec (hop := hop) (owed := s.owed_up.to_slice)
    hinv.owed_up_start_lt hinv.owed_up_len_le
    (by simp [Slice.length, Array.val_to_slice, s.owed_up.property])
    s.owed_up_len.val 0#usize (by scalar_tac) (Nat.zero_le _)
  refine ⟨b, ?_, ?_⟩
  · unfold Link.owes_failure
    change Std.bind (Array.Insts.CoreConvertAsRefSlice.as_ref s.owed_up) _ = ok b
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok]; exact hb
  · rw [hiff]; constructor
    · rintro ⟨j, _, hj2, x, hgx, hmx⟩; exact ⟨j, hj2, x, by simpa [Array.val_to_slice] using hgx, hmx⟩
    · rintro ⟨j, hj2, x, hgx, hmx⟩; exact ⟨j, Nat.zero_le _, hj2, x, by simpa [Array.val_to_slice] using hgx, hmx⟩

theorem places_owes_failure_true_iff {s : PLink} (hinv : PlacesLinkInv s)
    {hop : fictionet_core.addresses.Address} :
    Link.owes_failure placesMem s hop = ok true ↔
      ∃ k < s.owed_up_len.val, ∃ x,
        s.owed_up.val[(s.owed_up_start.val + k) % 32]? = some x ∧ OwedUpMatches hop x := by
  obtain ⟨b, hb, hiff⟩ := places_owes_failure_spec hinv hop
  constructor
  · intro ht; rw [hb] at ht; exact hiff.mp (Library.ok_inj ht)
  · intro hex; rw [hb, hiff.mpr hex]

theorem places_owes_failure_mono {s s' : PLink} (hinv : PlacesLinkInv s) (hinv' : PlacesLinkInv s')
    (_hst : s'.owed_up_start = s.owed_up_start)
    (hlen : s.owed_up_len.val ≤ s'.owed_up_len.val)
    (hkeep : ∀ k < s.owed_up_len.val,
      s'.owed_up.val[(s'.owed_up_start.val + k) % 32]? = s.owed_up.val[(s.owed_up_start.val + k) % 32]?)
    {hop : fictionet_core.addresses.Address}
    (h : Link.owes_failure placesMem s hop = ok true) :
    Link.owes_failure placesMem s' hop = ok true := by
  obtain ⟨k, hk, x, hgx, hmx⟩ := (places_owes_failure_true_iff hinv).mp h
  exact (places_owes_failure_true_iff hinv').mpr ⟨k, Nat.lt_of_lt_of_le hk hlen, x, by rw [hkeep k hk]; exact hgx, hmx⟩

theorem places_owes_failure_of_queue_up {s s' : PLink} {item : OwedUp} {cap : Usize} {b : Bool}
    (hinv : PlacesLinkInv s) (hinv' : PlacesLinkInv s') (hcap : cap = 32#usize)
    (hqu : Link.queue_up placesMem s item cap = ok (b, s')) :
    (∀ hop, Link.owes_failure placesMem s hop = ok true → Link.owes_failure placesMem s' hop = ok true) ∧
    (b = true → ∀ hop, OwedUpMatches hop item → Link.owes_failure placesMem s' hop = ok true) := by
  subst hcap
  cases (LinkEffect.queue_up_effect placesMem s item 32#usize b s').mp hqu with
  | full => exact ⟨fun _ h => h, fun hc => by cases hc⟩
  | @queued capacity place len ring ring' back hroom hcap0 hnext hread hwrite hcnt =>
    have hcap32 : capacity = 32#usize := Library.ok_inj (hcap0.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := hroom
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hinv.owed_up_start_lt hlt32
    have hpeq : place = p0 := Library.ok_inj (hnext.symm.trans hp0)
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [hpeq, hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val := places_array_update_val s.owed_up hplt hread hwrite
    have hlen_val : len.val = s.owed_up_len.val + 1 := hcnt
    refine ⟨fun hop h => places_owes_failure_mono hinv hinv' rfl (by dsimp only; omega) (fun k hk => ?_) h,
      fun _ hop hmx => (places_owes_failure_true_iff hinv').mpr ⟨s.owed_up_len.val, by dsimp only; omega, item, ?_, hmx⟩⟩
    · dsimp only; rw [hring_val, List.getElem?_set_ne (by rw [hpm]; omega)]
    · dsimp only; rw [hring_val, ← hpm, List.getElem?_set_self (by rw [s.owed_up.property]; exact hplt)]

theorem places_owes_failure_of_owe_up {s s' : PLink} {item : OwedUp} {b : Bool}
    (hinv : PlacesLinkInv s) (hinv' : PlacesLinkInv s')
    (howe : Link.owe_up placesMem s item = ok (b, s')) :
    ∀ hop, Link.owes_failure placesMem s hop = ok true → Link.owes_failure placesMem s' hop = ok true := by
  cases (LinkEffect.owe_up_effect placesMem s item b s').mp howe with
  | full _ => exact fun _ h => h
  | @queued cap place len ring ring' back hroom hcap0 hnext hread hwrite hcnt =>
    have hcap32 : cap = 32#usize := Library.ok_inj (hcap0.symm.trans (Effect.Interface.places_up_capacity_eq s))
    subst hcap32
    have hlt32 : s.owed_up_len.val < 32 := by have h16 := hinv.upward_notices_eq; rw [h16] at hroom; scalar_tac
    obtain ⟨p0, hp0, hp0v⟩ := LinkLayerState.ring_at_spec s.owed_up_start s.owed_up_len 32#usize hinv.owed_up_start_lt hlt32
    have hpeq : place = p0 := Library.ok_inj (hnext.symm.trans hp0)
    have hpm : place.val = (s.owed_up_start.val + s.owed_up_len.val) % 32 := by rw [hpeq, hp0v]; rfl
    have hplt : place.val < 32 := by omega
    have hring_val := places_array_update_val s.owed_up hplt hread hwrite
    have hlen_val : len.val = s.owed_up_len.val + 1 := hcnt
    intro hop h
    exact places_owes_failure_mono hinv hinv' rfl (by dsimp only; omega)
      (fun k hk => by dsimp only; rw [hring_val, List.getElem?_set_ne (by rw [hpm]; omega)]) h

/-! ## 2. `Link.resolving` helpers -/

theorem places_resolving_bare_false {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {hop : fictionet_core.addresses.Address}
    (h : PlacesLinkStateRel p set v s) (hip : s.medium = .Ip)
    (hres : Link.resolving placesMem s hop = ok true) : False := by
  cases hop with
  | V4 a =>
    unfold Link.resolving at hres; simp only [lift, Std.bind_ok] at hres
    obtain ⟨at_, _, hres⟩ := Library.bind_ok_inv hres
    obtain ⟨len, hlen, hres⟩ := Library.bind_ok_inv hres
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    by_cases hge : at_ ≥ 8#usize
    · rw [ite_eq_left hge] at hres; cases Library.ok_inj hres
    · rw [ite_eq_right hge] at hres
      obtain ⟨sl, hsl, hres⟩ := Library.bind_ok_inv hres
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, hres⟩ := Library.bind_ok_inv hres
      obtain ⟨_, hgn⟩ := places_slice_get_eq s.neighbours hn
      have hemp := (h.bare_quiet hip).neighbours_empty n (List.mem_of_getElem? hgn)
      obtain ⟨bp, hbp, hres⟩ := Library.bind_ok_inv hres
      rw [LinkEffect.pending_eq, hemp] at hbp; obtain rfl := Library.ok_inj hbp
      obtain ⟨b1, _, hres⟩ := Library.bind_ok_inv hres
      simp [LinkEffect.isPending] at hres
  | V6 a =>
    obtain ⟨at_, row, hpl, hat, hget, hra, _, _⟩ := places_resolving_v6_true hres
    have hne0 : row.address ≠ 0#u128 := by
      have := (Top.places_nd_place_spec hpl).2.1 hat; rw [← hra] at this; exact this.1
    exact hne0 (h.extra.ip_cache_empty hip at_.val hat row hget)

theorem places_resolving_v4_of_row {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {a : Std.Array U8 4#usize} {j : Nat} {n : Neighbour}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (hj : j < 8) (hget : s.neighbours.val[j]? = some n)
    (haddr : n.address = core.num.U32.from_be_bytes a)
    (hp : n.kept = .Wanted ∨ n.kept = .Unresolved) (hw : n.want = .Yes) :
    Link.resolving placesMem s (.V4 a) = ok true := by
  obtain ⟨b, hb⟩ := Top.places_resolving_ok s (.V4 a) h.inv.neighbours_used_le
  cases b with
  | true => exact hb
  | false =>
    exfalso
    unfold Link.resolving at hb; simp only [lift, Std.bind_ok] at hb
    obtain ⟨at_, hpl, hb⟩ := Library.bind_ok_inv hb
    obtain ⟨len, hlen, hb⟩ := Library.bind_ok_inv hb
    rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
    obtain ⟨_, hfound, hskip⟩ := places_place_of_spec h heth hpl
    have hne : n.kept ≠ .Empty := by rcases hp with h0 | h0 <;> rw [h0] <;> simp
    by_cases hge : at_ ≥ 8#usize
    · have h8 : at_.val = 8 := by have := (places_place_of_spec h heth hpl).1; scalar_tac
      exact hskip h8 j hj n hget hne haddr
    · rw [ite_eq_right hge] at hb
      have hatlt : at_.val < 8 := by scalar_tac
      obtain ⟨r, hgr, hrne, hra⟩ := hfound hatlt
      have heq_idx : at_.val = j := by
        by_contra hne_idx
        exact (h.lookup_inv heth).v4_nb_nodup at_.val j hatlt hj hne_idx r n hgr hget hrne hne (hra.trans haddr.symm)
      rw [heq_idx, hget] at hgr; obtain rfl := Option.some.inj hgr
      obtain ⟨sl, hsl, hb⟩ := Library.bind_ok_inv hb
      change Array.Insts.CoreConvertAsRefSlice.as_ref s.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨r', hr', hb⟩ := Library.bind_ok_inv hb
      obtain ⟨_, hgr'⟩ := places_slice_get_eq s.neighbours hr'
      rw [heq_idx, hget] at hgr'; obtain rfl := Option.some.inj hgr'
      obtain ⟨bp, hbp, hb⟩ := Library.bind_ok_inv hb
      rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
      have hpt : LinkEffect.isPending n.kept = true := by rcases hp with h0 | h0 <;> rw [h0] <;> rfl
      rw [hpt, hw] at hb; simp at hb

theorem places_resolving_v6_of_row {s : PLink} {a : Std.Array U8 16#usize} {j : Nat} {n : nd.Neighbour6}
    (hextra : Top.ExtraSettleInv s) (hj : j < 8) (hget : s.nd.cache.val[j]? = some n)
    (haddr : n.address = core.num.U128.from_be_bytes a) (hne0 : n.address ≠ 0#u128)
    (hf : n.failed = false) (hinc : n.entry.reach = .Incomplete) :
    Link.resolving placesMem s (.V6 a) = ok true := by
  unfold Link.resolving; simp only [lift, Std.bind_ok]
  obtain ⟨idx, hpl, _⟩ := Top.places_nd_place_ok s.nd (core.num.U128.from_be_bytes a)
  have hidx_eq : idx.val = j := by
    let jU : Usize := UScalar.ofNat j (by scalar_tac)
    have hjU : jU.val = j := by dsimp only [jU]; scalar_tac
    have := Top.places_nd_place_eq_of_nodup hextra (j := jU) (by rw [hjU]; exact hj)
      (by rw [hjU]; exact hget) hne0 (haddr ▸ hpl)
    exact (congrArg UScalar.val this).trans hjU
  unfold nd.Nd.entry; rw [hpl, Std.bind_ok]
  have hasref : placesMem.coreconvertAsRefSelf_Neighbours6SliceNeighbour6Inst.as_ref s.nd.cache =
      ok s.nd.cache.to_slice := LinkLayerState.array_as_ref_eq s.nd.cache
  rw [hasref, Std.bind_ok]; dsimp only
  have h8 : Slice.len s.nd.cache.to_slice = 8#usize :=
    UScalar.eq_of_val_eq (by rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.cache.property])
  rw [h8, ite_eq_right (fun hc => by have : idx.val = (8#usize).val := congrArg UScalar.val hc; scalar_tac)]
  obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice idx (by rw [Slice.length, Array.val_to_slice, s.nd.cache.property, hidx_eq]; exact hj))
  rw [hr, Std.bind_ok]
  have hr_eq : r = n := by
    have hg : s.nd.cache.val[j]? = some r := by
      rw [← hidx_eq, List.getElem?_eq_getElem (by rw [s.nd.cache.property, hidx_eq]; exact hj)]
      simpa [Array.val_to_slice] using congrArg some hrv.symm
    rw [hget] at hg; exact (Option.some.inj hg).symm
  rw [hr_eq, hf]; simp [hinc]

/-! ## 3. Preservation across `advance`, `deferred`, `header`, `wrap` -/

theorem places_hopBacked_of_fields {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hmed : s'.medium = s.medium) (hnb : s'.neighbours = s.neighbours)
    (hc : s'.nd.cache = s.nd.cache)
    (hou : s'.owed_up = s.owed_up) (host : s'.owed_up_start = s.owed_up_start)
    (holen : s'.owed_up_len = s.owed_up_len)
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  rcases hb with hres | howe
  · left
    cases hm : s.medium with
    | Ip => exact (places_resolving_bare_false h hm hres).elim
    | Ethernet =>
      cases hop with
      | V4 a =>
        obtain ⟨n, hn, hna, hp, hw⟩ := places_resolving_v4_true h hm hres
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        exact places_resolving_v4_of_row h' (hmed.trans hm) (by rw [s.neighbours.property] at hj; exact hj)
          (by rw [hnb, List.getElem?_eq_getElem hj]) hna hp hw
      | V6 a =>
        obtain ⟨at_, row, hpl, hat, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true hres
        have hne0 : row.address ≠ 0#u128 := by
          have := (Top.places_nd_place_spec hpl).2.1 hat; rw [← hra] at this; exact this.1
        exact places_resolving_v6_of_row h'.extra hat (by rw [hc]; exact hget) hra hne0 hrf hrinc
  · right
    exact places_owes_failure_mono h.inv h'.inv host (by rw [holen]) (fun k _ => by rw [hou, host]) howe

theorem places_hopBacked_advance {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hrun : Link.advance placesMem s now = ok s') {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  rw [LinkEffect.advance_eq] at hrun; obtain rfl := Library.ok_inj hrun
  exact places_hopBacked_of_fields h h' rfl rfl rfl rfl rfl rfl hb

theorem places_hopBacked_deferred {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred placesMem s now = ok s')
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  rw [LinkEffect.deferred_eq] at hrun; obtain rfl := Library.ok_inj hrun
  exact places_hopBacked_of_fields h h' rfl rfl rfl rfl rfl rfl hb

theorem places_hopBacked_header {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink} {req : fictionet_interface_packets.Frame U32} {res}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header placesMem s req = ok (res, s'))
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  have hfr := (Top.places_header_inv_frame h.inv hrun).2
  exact places_hopBacked_of_fields h h' (by rw [hfr]) (by rw [hfr]) (by rw [hfr])
    (by rw [hfr]) (by rw [hfr]) (by rw [hfr]) hb

theorem places_hopBacked_wrap {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink} {now : U64} {req : fictionet_interface_packets.Frame U32} {out out1 : Slice U8}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap placesMem s now req out = ok (s', out1))
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  let P (a : PLink) : Prop :=
    a.medium = s.medium ∧ a.neighbours = s.neighbours ∧
    a.owed_up = s.owed_up ∧ a.owed_up_start = s.owed_up_start ∧ a.owed_up_len = s.owed_up_len ∧
    ∀ j < 8, ∀ r, s.nd.cache.val[j]? = some r → r.address ≠ 0#u128 →
      r.failed = false → r.entry.reach = .Incomplete → a.nd.cache.val[j]? = some r
  have hP : P s' :=
    places_wrap_pres (P := P) h.inv h.extra ⟨rfl, rfl, rfl, rfl, rfl, fun _ _ _ hg _ _ _ => hg⟩
      (fun {a b _} _ _ hPa hd => by
        have hfr := Effect.Interface.places_destination_for_send_frame hd
        exact ⟨(show b.medium = a.medium by rw [hfr]).trans hPa.1, (show b.neighbours = a.neighbours by rw [hfr]).trans hPa.2.1,
          (show b.owed_up = a.owed_up by rw [hfr]).trans hPa.2.2.1, (show b.owed_up_start = a.owed_up_start by rw [hfr]).trans hPa.2.2.2.1,
          (show b.owed_up_len = a.owed_up_len by rw [hfr]).trans hPa.2.2.2.2.1,
          fun j hj r hg hnz hf hinc => by rw [show b.nd.cache = a.nd.cache by rw [hfr]]; exact hPa.2.2.2.2.2 j hj r hg hnz hf hinc⟩)
      (fun {a b} _ _ _ hPa hadv => by
        have hfr := Library.ok_inj (hadv.symm.trans (LinkEffect.advance_eq placesMem a _))
        exact ⟨(show b.medium = a.medium by rw [hfr]; rfl).trans hPa.1, (show b.neighbours = a.neighbours by rw [hfr]; rfl).trans hPa.2.1,
          (show b.owed_up = a.owed_up by rw [hfr]; rfl).trans hPa.2.2.1, (show b.owed_up_start = a.owed_up_start by rw [hfr]; rfl).trans hPa.2.2.2.1,
          (show b.owed_up_len = a.owed_up_len by rw [hfr]; rfl).trans hPa.2.2.2.2.1,
          fun j hj r hg hnz hf hinc => by rw [show b.nd.cache = a.nd.cache by rw [hfr]; rfl]; exact hPa.2.2.2.2.2 j hj r hg hnz hf hinc⟩)
      (fun _ _ _ _ hPa => hPa)
      (fun {_ _ pl row _} _ hx _ _ hPa hplt8 hgetn hne0 hcase happ => by
        obtain ⟨at1, hpl1, _, hother, _⟩ := places_apply6_existing_slot hplt8 hgetn rfl hne0 happ
        have hat1 : at1 = pl := Top.places_nd_place_eq_of_nodup hx hplt8 hgetn hne0 hpl1
        obtain ⟨hm, hnb, hou, hous, houl⟩ := places_apply6_no_actions_some_fields hplt8 hgetn rfl hne0 happ
        refine ⟨hm.trans hPa.1, hnb.trans hPa.2.1, hou.trans hPa.2.2.1, hous.trans hPa.2.2.2.1,
          houl.trans hPa.2.2.2.2.1, fun j hj r hg hnz hf hinc => ?_⟩
        have hgj := hPa.2.2.2.2.2 j hj r hg hnz hf hinc
        have hne : j ≠ pl.val := fun heq => by
          rw [heq, hgetn] at hgj; obtain rfl := Option.some.inj hgj
          rcases hcase with ⟨_, hrc, _, _⟩ | ⟨hrc, _⟩ <;> rw [hrc] at hinc <;> cases hinc
        rw [hother j (hat1 ▸ hne)]; exact hgj)
      hrun
  rcases hb with hres | howe
  · left
    cases hm : s.medium with
    | Ip => exact (places_resolving_bare_false h hm hres).elim
    | Ethernet =>
      cases hop with
      | V4 b =>
        obtain ⟨n, hn, hna, hp, hw⟩ := places_resolving_v4_true h hm hres
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
        exact places_resolving_v4_of_row h' (hP.1.trans hm)
          (by rw [s.neighbours.property] at hj; exact hj)
          (by rw [hP.2.1, List.getElem?_eq_getElem hj]) hna hp hw
      | V6 b =>
        obtain ⟨at_, row, hpl, hat, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true hres
        have hne0 : row.address ≠ 0#u128 := by
          have := (Top.places_nd_place_spec hpl).2.1 hat; rw [← hra] at this; exact this.1
        exact places_resolving_v6_of_row h'.extra hat (hP.2.2.2.2.2 at_.val hat row hget hne0 hrf hrinc) hra hne0 hrf hrinc
  · right
    exact places_owes_failure_mono h.inv h'.inv hP.2.2.2.1 (by rw [hP.2.2.2.2.1])
      (fun _ _ => by rw [hP.2.2.1, hP.2.2.2.1]) howe


end RouterProofs.Contained.Link
