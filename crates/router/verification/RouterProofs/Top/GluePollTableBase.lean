import RouterProofs.Top.GluePollMsg
import RouterProofs.Work.TableRest

/-! # Family-aware tight `Table` work bounds (lookup, broadcast, and stop)

Tight step bounds for `Table::{is_for_many, may_be_told, stop, find}` and shared
per-port interface leaf bounds (`glue_broadcasts_le`, `glue_has_unicast_le`,
`glue_owns_le`, `glue_follow_route_ports_work`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept
open Counted (Bounded)

set_option autoImplicit false

namespace RouterProofs.Top

section GlueTableBase

variable {D Ports Routes : Type}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes RouteBy)
  (portsIn : Ports → List (interface.Port D))
  (routesIn : Routes → List RouteBy)

theorem glue_broadcasts_le : 1 + Counted.interface.at.cost + Work.Interface.usedBroadcastsCost ≤ 45 := by
  have hb := usedBroadcastsCost_tight; cost_norm; omega

theorem glue_usedIsShared_le : Work.Interface.usedIsSharedCost ≤ 80 := by
  unfold Work.Interface.usedIsSharedCost; cost_norm; omega

theorem glue_usedLinkLocal_le : Work.Interface.usedLinkLocalCost ≤ 40 := by
  unfold Work.Interface.usedLinkLocalCost; cost_norm; omega

theorem glue_has_unicast_le (s : Slice (interface.Port D)) (a : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.has_unicast s a) (1 + 29 * s.length) := by
  have hh : 1 + Counted.interface.at.cost + Work.Interface.givenAddrsHoldsCost ≤ 29 := by
    unfold Work.Interface.givenAddrsHoldsCost; cost_norm; omega
  exact (Work.Interface.has_unicast_work s a).mono (by
    have := Nat.mul_le_mul_left s.length hh; omega)

theorem glue_owns_le (s : Slice (interface.Port D)) (f : rules.Origin) (a : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.owns s f a) (90 + 89 * s.length) := by
  have ho := ownsBound_tight s.length
  exact (Work.Interface.owns_work s f a).mono (by unfold ownsBound at ho; omega)

theorem glue_table_is_for_many_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (seen : header.Seen) :
    Bounded (Counted.table.Table.is_for_many portRoom routeRoom t seen)
      (10 + 46 * (portsIn t.ports).length) := by
  have hb := glue_broadcasts_le
  have hg : Counted.kinds.is_group.cost ≤ 2 := by cost_norm; omega
  exact (Work.table_is_for_many_bounded hPorts routeRoom t seen
    (fun s p => (Work.Interface.broadcasts_work s p seen.destination).mono hb)).mono (by
    have := Nat.mul_le_mul_left (portsIn t.ports).length (show 1 + 45 ≤ 46 by decide); omega)

theorem glue_table_may_be_told_v4_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (seen : header.Seen) (a4 : Array U8 4#usize)
    (hsrc : seen.source = .V4 a4) :
    Bounded (Counted.table.Table.may_be_told portRoom routeRoom t seen)
      (140 + 92 * (portsIn t.ports).length) := by
  have hb := glue_broadcasts_le
  exact (Work.table_may_be_told_bounded hPorts routeRoom t seen
    (header_may_be_told_v4_work seen a4 hsrc)
    (fun s p a => (Work.Interface.broadcasts_work s p a).mono hb)).mono (by omega)

theorem glue_table_may_be_told_any_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (seen : header.Seen) :
    Bounded (Counted.table.Table.may_be_told portRoom routeRoom t seen)
      (140 + 2 * seen.octets.length + 92 * (portsIn t.ports).length) := by
  have hb := glue_broadcasts_le
  have hm : 2 * Work.Kinds.isUnicastCost + Counted.kinds.is_v4.cost +
      Counted.kinds.is_link_local.cost + Counted.header.ipv4_header_len.cost +
      Counted.header.asks_or_answers.cost + 70 ≤ 130 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  exact (Work.table_may_be_told_bounded hPorts routeRoom t seen
    ((Work.Header.may_be_told_work Work.Kinds.is_unicast_work seen).mono
      (K' := 130 + 2 * seen.octets.length) (by omega))
    (fun s p a => (Work.Interface.broadcasts_work s p a).mono hb)).mono (by omega)

private theorem glue_follow_one_ports_work (ports : Slice (interface.Port D))
    (orig : rules.Origin) {O : Nat}
    (hOwns : ∀ a, Bounded (Counted.interface.owns ports orig a) O)
    (header : Slice U8) (j : Usize) (me : Array U8 4#usize) :
    Bounded (Counted.options.follow_one header j ports orig me)
      (O + Counted.options.quad.cost * 2 + 20) := by
  unfold Counted.options.follow_one
  have ho := hOwns
  have hsize : ∀ (a : Array U8 4#usize) s,
      (Std.lift (Array.to_slice a) : Result (Slice U8)) = ok s → s.length = 4 :=
    fun a _ h => fictionet_proto_ip.Counted.lifted_array_slice_length a h
  bound_done_split

private theorem glue_follow_one_done_work (ports : Slice (interface.Port D))
    (orig : rules.Origin) (header : Slice U8) (j : Usize) (me : Array U8 4#usize)
    (h2lt : j.val + 2 < header.length)
    (hgt : header.val[j.val + 1]!.val < header.val[j.val + 2]!.val) :
    Bounded (Counted.options.follow_one header j ports orig me) 1 := by
  unfold Counted.options.follow_one
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_lift fun i hi => Bounded.bind_lift fun i1 hi1 =>
    Bounded.bind_lift fun i2 hi2 => Bounded.bind_lift fun i3 hi3 => ?_
  have hiv : i.val = j.val + 2 := by have := Library.add_val hi; scalar_tac
  have hi2v : i2.val = j.val + 1 := by have := Library.add_val hi2; scalar_tac
  have hlen : header.val.length = header.length := rfl
  have hi1v : i1.val = header.val[j.val + 2]!.val := by
    obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec header i (by omega))
    obtain rfl := Library.ok_inj (hi1.symm.trans hx)
    rw [hxe, ← getElem!_pos header.val i.val (by omega), hiv]
  have hi3v : i3.val = header.val[j.val + 1]!.val := by
    obtain ⟨x, hx, hxe⟩ := Library.ok_of_spec (Slice.index_usize_spec header i2 (by omega))
    obtain rfl := Library.ok_inj (hi3.symm.trans hx)
    rw [hxe, ← getElem!_pos header.val i2.val (by omega), hi2v]
  bound_ite
  · exact Bounded.pure_le _ _
  · rename_i hng
    exfalso
    have : i1.val ≤ i3.val := by scalar_tac
    omega

theorem glue_follow_route_ports_work (ports : Slice (interface.Port D))
    (orig : rules.Origin) {O : Nat}
    (hOwns : ∀ a, Bounded (Counted.interface.owns ports orig a) O)
    (header : Slice U8) (me : Array U8 4#usize) (hvalid : Effect.Options.SourceRoutesOk header) :
    Bounded (Counted.options.follow_route header ports orig me)
      (1 + (1 + header.length * (Counted.options.end_of.cost + 4)) +
        (9 * (O + Counted.options.quad.cost * 2 + 25) + 25)) := by
  have hOwnsT : Effect.Options.OwnsTotal D := fun s f a =>
    Effect.Interface.owns_ok Effect.Interface.kindsTotal s f a
  have hloop : ∀ (h : Slice U8) (j : Usize),
      20 ≤ h.length → h.length ≤ 60 → 20 ≤ j.val → j.val + 1 < h.length →
      j.val + h.val[j.val + 1]!.val ≤ h.length →
      Effect.Options.RouteOptOk h.val[j.val + 1]!.val h.val[j.val + 2]!.val →
      Bounded (Counted.options.follow_route_loop h ports orig me j)
        (((h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4) *
          (O + Counted.options.quad.cost * 2 + 25) + 25) := by
    intro h j
    generalize hk : (h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 = k
    induction k using Nat.strong_induction_on generalizing h with
    | _ k ih =>
      subst hk; intro h20 h60 hj20 hj1 hfit hopt
      rw [Counted.options.follow_route_loop]
      by_cases hgt : h.val[j.val + 1]!.val < h.val[j.val + 2]!.val
      · refine Bounded.mono (Bounded.bind_dep (K₂ := 0)
          (glue_follow_one_done_work ports orig h j me (by have := hopt.1; omega) hgt) ?_) (by omega)
        intro pair c hrun
        rcases pair with ⟨cont, h1⟩
        have he := (Counted.options.follow_one.erase h j ports orig me (cont, h1)).mpr ⟨c, hrun⟩
        have hs := Effect.Options.follow_one_spec hOwnsT h j ports orig me h20 h60 hj20 hj1 hfit hopt
        rw [he, WP.spec_ok] at hs
        dsimp only at hs
        obtain ⟨_, _, _, hinc⟩ := hs
        cases cont with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true => obtain ⟨hple, _⟩ := hinc rfl; omega
      · have hk1 : 1 ≤ (h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 := by
          have ⟨_, hp3⟩ := hopt.2.2.2 (by omega); omega
        have hkm : ((h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 - 1) *
            (O + Counted.options.quad.cost * 2 + 25) + (O + Counted.options.quad.cost * 2 + 25) =
            ((h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4) *
            (O + Counted.options.quad.cost * 2 + 25) := by
          rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hk1]
        refine Bounded.mono (Bounded.bind_dep
          (K₂ := 1 + (((h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 - 1) *
            (O + Counted.options.quad.cost * 2 + 25) + 25))
          (glue_follow_one_ports_work ports orig hOwns h j me) ?_) (by omega)
        intro pair c hrun
        rcases pair with ⟨cont, h1⟩
        have he := (Counted.options.follow_one.erase h j ports orig me (cont, h1)).mpr ⟨c, hrun⟩
        have hs := Effect.Options.follow_one_spec hOwnsT h j ports orig me h20 h60 hj20 hj1 hfit hopt
        rw [he, WP.spec_ok] at hs
        dsimp only at hs
        obtain ⟨hlen1, hsz1, hopt1, hinc⟩ := hs
        cases cont with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_tick ?_
          obtain ⟨hple, hptr_inc⟩ := hinc rfl
          have ⟨_, hp3⟩ := hopt.2.2.2 hple
          have hdec : (h1.val[j.val + 1]!.val + 1 - h1.val[j.val + 2]!.val) / 4 <
              (h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 := by rw [hsz1, hptr_inc]; omega
          refine (ih _ hdec h1 rfl (by omega) (by omega) hj20 (by omega)
            (by rw [hsz1, hlen1]; exact hfit) hopt1).mono ?_
          have hmul := Nat.mul_le_mul_right (O + Counted.options.quad.cost * 2 + 25)
            (show (h1.val[j.val + 1]!.val + 1 - h1.val[j.val + 2]!.val) / 4 ≤
              (h.val[j.val + 1]!.val + 1 - h.val[j.val + 2]!.val) / 4 - 1 by rw [hsz1, hptr_inc]; omega)
          omega
  unfold Counted.options.follow_route
  refine Bounded.mono (Bounded.bind_tick
    (K := (1 + header.length * (Counted.options.end_of.cost + 4)) +
      (9 * (O + Counted.options.quad.cost * 2 + 25) + 25)) ?_) ?_
  · refine Bounded.bind_dep (Work.Options.route_of_work header) ?_
    intro o c hrun
    cases o with
    | none => exact Bounded.pure_le _ _
    | some pos =>
      have he := (Counted.options.route_of.erase header (some pos)).mpr ⟨c, hrun⟩
      have hs := Effect.Options.route_of_valid header hvalid
      rw [he, WP.spec_ok] at hs
      obtain ⟨hp20, hp1, hfit, hopt⟩ := hs
      refine (hloop header pos hvalid.1 hvalid.2.1 hp20 hp1 hfit hopt).mono ?_
      have hsz39 : header.val[pos.val + 1]!.val ≤ 39 := by
        have := hvalid.2.1; have := hopt.1; have := hopt.2.1; omega
      have hptr4 : 4 ≤ header.val[pos.val + 2]!.val := hopt.2.2.1
      have hmul := Nat.mul_le_mul_right (O + Counted.options.quad.cost * 2 + 25)
        (show (header.val[pos.val + 1]!.val + 1 - header.val[pos.val + 2]!.val) / 4 ≤ 9 by omega)
      omega
  · omega

private theorem glue_table_next_stop_v4_aux {D : Type} (ports : Slice (interface.Port D))
    (from_ : rules.Origin) (p hdr : Slice U8) {H F : Nat}
    (hhdr : header.header4 p = ok hdr) (hhdr60 : hdr.length ≤ 60)
    (hokH : Effect.Options.OptionsOk hdr)
    (hHdr : Bounded (Counted.header.header4 p) H)
    (hFol : ∀ s : Slice U8, s.length ≤ 60 → Effect.Options.SourceRoutesOk s →
      Bounded (Counted.options.follow_route s ports from_ (Array.repeat 4#usize 0#u8)) F) :
    Bounded (Counted.table.next_stop ports from_ p) (62 + H + F) := by
  unfold Counted.table.next_stop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hHdr (fun h2 c2 hh2 => ?_) (by omega)
  have hh2Nat := (Counted.header.header4.erase p h2).mpr ⟨c2, hh2⟩
  have hh2eq : h2 = hdr := Library.ok_inj (hh2Nat.symm.trans hhdr)
  subst h2
  refine Bounded.bind_lift fun pr hpr => ?_
  rcases pr with ⟨s, bk0⟩
  dsimp only
  obtain ⟨hle60, _, hslen, hbk0⟩ := glue_array_index_mut_range_to _ _ s bk0 hpr
  have h60v : (60#usize : Usize).val = 60 := by decide
  have hcopy : Bounded (_root_.Counted.copy_from_slice core.marker.CopyU8 s hdr) 61 :=
    Bounded.copy_from_slice_le core.marker.CopyU8 s hdr (X := 60) (by omega)
  refine Bounded.bind_sub hcopy (fun s1 cs1 hs1 => ?_) (by omega)
  have hs1eq : s1.val = hdr.val := by
    have hcopyE := (_root_.Counted.Erases.of (_root_.Counted.Up.copy_from_slice core.marker.CopyU8 s hdr)
      (_root_.Counted.Down.copy_from_slice core.marker.CopyU8 s hdr) s1).mpr ⟨cs1, hs1⟩
    simp only [core.slice.Slice.copy_from_slice] at hcopyE
    split at hcopyE
    · obtain rfl := Library.ok_inj hcopyE; rfl
    · simp at hcopyE
  refine Bounded.bind_lift fun pr1 hpr1 => ?_
  rcases pr1 with ⟨s2, _⟩
  dsimp only
  have hs2eq : s2.val = hdr.val := by
    have h2v := (glue_array_index_mut_range_to _ _ s2 _ hpr1).2.1
    have h1l : s1.length = (Slice.len hdr).val := by
      rw [Slice.length, hs1eq]; exact rfl
    rw [h2v, hbk0 s1 h1l, hs1eq]
  have hs2sr : Effect.Options.SourceRoutesOk s2 := by
    have hsr := Effect.Options.optionsOk_to_sourceRoutesOk hdr hokH
    have heqS : s2 = hdr := (Slice.eq_iff s2 hdr).mpr hs2eq
    rw [heqS]; exact hsr
  have hs2len : s2.length ≤ 60 := by rw [Slice.length, hs2eq]; exact hhdr60
  refine Bounded.bind_sub (hFol s2 hs2len hs2sr) (fun _ _ _ => ?_) (by omega)
  exact Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ =>
    Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => Bounded.pure_le _ _

private theorem glue_table_stop_v4_aux {D Ports Routes : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (portsIn : Ports → List (interface.Port D))
    (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (h20 : 20 ≤ seen.octets.length)
    (hihl : (seen.octets.val[0]!.val % 16) * 4 ≤ seen.octets.length)
    (hopts : ∀ hdr, header.header4 seen.octets = ok hdr → Effect.Options.OptionsOk hdr)
    (hplain : seen.is_plain = false)
    {H R S O F : Nat}
    (hHdr : Bounded (Counted.header.header4 seen.octets) H)
    (hHas : ∀ hdr : Slice U8, hdr.length ≤ 60 → Bounded (Counted.options.has_route hdr) R)
    (hStrict : ∀ hdr : Slice U8, hdr.length ≤ 60 → Bounded (Counted.options.is_strict hdr) S)
    (hOwns : ∀ (s : Slice (interface.Port D)) a, s.length = (portsIn t.ports).length →
      Bounded (Counted.interface.owns s from_ a) O)
    (hFol : ∀ (s : Slice (interface.Port D)) (hdr : Slice U8),
      s.length = (portsIn t.ports).length → hdr.length ≤ 60 → Effect.Options.SourceRoutesOk hdr →
      Bounded (Counted.options.follow_route hdr s from_ (Array.repeat 4#usize 0#u8)) F) :
    Bounded (Counted.table.Table.stop portRoom routeRoom t from_ seen)
      (64 + 2 * H + R + S + O + F + Counted.table.Stop.at.cost + Counted.kinds.same.cost) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  unfold Counted.table.Table.stop
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.storage_known_sub hall ?_ (by omega)
  rw [hplain]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine Bounded.bind_sub hHdr (fun hdr ch hhdr => ?_) (by omega)
  have hhdrNat := (Counted.header.header4.erase seen.octets hdr).mpr ⟨ch, hhdr⟩
  obtain ⟨hdr', hhdr', _, hhdr60, _⟩ :=
    Library.ok_of_spec (Effect.Header.header4_spec seen.octets (by omega) hihl)
  obtain rfl := Library.ok_inj (hhdrNat.symm.trans hhdr')
  have hokH : Effect.Options.OptionsOk hdr := hopts hdr hhdrNat
  refine Bounded.bind_sub (hHas hdr hhdr60) (fun hasR _ _ => ?_) (by omega)
  cases hasR with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub (hStrict hdr hhdr60) (fun isS _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hOwns ports seen.destination hplen) (fun owns _ _ => ?_) (by omega)
    cases owns with
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub (glue_table_next_stop_v4_aux ports from_ seen.octets hdr
        hhdrNat hhdr60 hokH hHdr (fun s h60 hsr => hFol ports s hplen h60 hsr))
        (fun addr _ _ => ?_) (by omega)
      refine Bounded.bind_sub (Counted.kinds.same.bounded addr seen.destination)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases isS with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
          (fun _ _ _ => Bounded.pure_le _ _) (by omega)

private theorem stop_v4_arith (h e q a m n : Nat)
    (hfix : 64 + 2 * h + (2 + 60 * (e + 4)) + (2 + 60 * (e + 4)) + 90 +
      (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 25)) + a + m ≤ 2200) :
    64 + 2 * h + (2 + 60 * (e + 4)) + (2 + 60 * (e + 4)) + (90 + 89 * n) +
      (1 + (1 + 60 * (e + 4)) + (9 * ((90 + 89 * n) + q * 2 + 25) + 25)) + a + m ≤ 2200 + 890 * n := by
  have h9 : 9 * 89 = 801 := by decide
  have h89 : 89 + 801 = 890 := by decide
  have h1 : 9 * ((90 + 89 * n) + q * 2 + 25) = 9 * (90 + q * 2 + 25) + 801 * n := by
    have hswap : (90 + 89 * n) + q * 2 + 25 = (90 + q * 2 + 25) + 89 * n := by ac_rfl
    rw [hswap, Nat.mul_add, ← Nat.mul_assoc, h9]
  have h2 : 89 * n + 801 * n = 890 * n := by rw [← Nat.add_mul, h89]
  rw [h1]
  have h3 : 64 + 2 * h + (2 + 60 * (e + 4)) + (2 + 60 * (e + 4)) + (90 + 89 * n) +
      (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 801 * n + 25)) + a + m =
      (64 + 2 * h + (2 + 60 * (e + 4)) + (2 + 60 * (e + 4)) + 90 +
        (1 + (1 + 60 * (e + 4)) + (9 * (90 + q * 2 + 25) + 25)) + a + m) + (89 * n + 801 * n) := by
    ac_rfl
  rw [h3, h2]
  exact Nat.add_le_add_right hfix (890 * n)

theorem glue_table_stop_v4_work (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen) (hfault : seen.fault = none) :
    Bounded (Counted.table.Table.stop portRoom routeRoom t from_ seen)
      (if seen.is_plain then 10 else 2200 + 890 * (portsIn t.ports).length) := by
  cases hp : seen.is_plain with
  | true =>
    obtain ⟨ports, hall, _, _, _⟩ := Room.all_spec hPorts t.ports
    have hc0 : 1 + 1 + Counted.table.Stop.at.cost ≤ 10 := by cost_norm; omega
    unfold Counted.table.Table.stop
    rw [hp]; simp only [↓reduceIte]
    exact (Bounded.bind_tick (Bounded.storage_known hall
      (Bounded.bind_dep (Counted.table.Stop.at.bounded seen.destination) (K₂ := 0)
        (fun _ _ _ => Bounded.pure_le _ _)))).mono (by omega)
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rcases hvalid with ⟨_, _, _, _, h20, _, _, hihl_le, _, hopts⟩ | ⟨_, _, _, _, _, _, hpl, _⟩
    · have hcFix : 64 + 2 * Counted.header.header4.cost +
          (2 + 60 * (Counted.options.end_of.cost + 4)) +
          (2 + 60 * (Counted.options.end_of.cost + 4)) + 90 +
          (1 + (1 + 60 * (Counted.options.end_of.cost + 4)) +
            (9 * (90 + Counted.options.quad.cost * 2 + 25) + 25)) +
          Counted.table.Stop.at.cost + Counted.kinds.same.cost ≤ 2200 := by cost_norm; omega
      exact (glue_table_stop_v4_aux portRoom routeRoom portsIn hPorts t from_ seen h20 hihl_le
        (hopts hfault) hp (Counted.header.header4.bounded seen.octets)
        (fun hdr h60 => (Work.Options.has_route_work hdr).mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ h60) 2))
        (fun hdr h60 => (Work.Options.is_strict_work hdr).mono
          (Nat.add_le_add_left (Nat.mul_le_mul_right _ h60) 2))
        (fun s a hs => hs ▸ glue_owns_le s from_ a)
        (fun s hdr hs h60 hsr =>
          (glue_follow_route_ports_work s from_ (fun a => hs ▸ glue_owns_le s from_ a) hdr _ hsr).mono
            (Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
              (Nat.mul_le_mul_right _ h60) 1) 1) _))).mono
        (stop_v4_arith _ _ _ _ _ _ hcFix)
    · rw [hp] at hpl; cases hpl

private theorem table_next_stop_v4 {ports : Slice (interface.Port D)} {from_ : rules.Origin}
    {p : Slice U8} {addr : fictionet_core.addresses.Address}
    (h : table.next_stop ports from_ p = ok addr) :
    ∃ b4, addr = .V4 b4 := by
  unfold table.next_stop at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1
  simp only [Std.uncurry_apply_pair] at h2
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
  simp only [Std.uncurry_apply_pair] at h4
  obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5
  obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
  obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
  obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8
  obtain rfl := Library.ok_inj h9
  exact ⟨_, rfl⟩

private theorem table_stop_v4 {t : table.Table Ports Routes} {from_ : rules.Origin}
    {seen : header.Seen} {a4 : Array U8 4#usize} {st : table.Stop}
    (hdst : seen.destination = .V4 a4)
    (h : table.Table.stop portRoom routeRoom t from_ seen = ok (.Ok st)) :
    ∃ b4, st.address = .V4 b4 := by
  unfold table.Table.stop at h
  obtain ⟨ports, _, h1⟩ := Library.bind_ok_inv h
  cases hpl : seen.is_plain with
  | true =>
    rw [hpl] at h1; simp only [↓reduceIte] at h1
    obtain ⟨s, hs, h2⟩ := Library.bind_ok_inv h1
    obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h2)
    unfold table.Stop.at at hs; obtain rfl := Library.ok_inj hs
    exact ⟨a4, hdst⟩
  | false =>
    rw [hpl] at h1; simp only [Bool.false_eq_true, ↓reduceIte] at h1
    obtain ⟨hdr, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨hasR, _, h3⟩ := Library.bind_ok_inv h2
    cases hasR with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h3
      obtain ⟨s, hs, h4⟩ := Library.bind_ok_inv h3
      obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h4)
      unfold table.Stop.at at hs; obtain rfl := Library.ok_inj hs
      exact ⟨a4, hdst⟩
    | true =>
      simp only [↓reduceIte] at h3
      obtain ⟨isS, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨owns, _, h5⟩ := Library.bind_ok_inv h4
      cases owns with
      | true =>
        simp only [↓reduceIte] at h5
        obtain ⟨addr, hns, h6⟩ := Library.bind_ok_inv h5
        obtain ⟨_, _, h7⟩ := Library.bind_ok_inv h6
        obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h7)
        exact table_next_stop_v4 hns
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h5
        cases isS with
        | true => simp only [↓reduceIte] at h5; cases Library.ok_inj h5
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h5
          obtain ⟨s, hs, h6⟩ := Library.bind_ok_inv h5
          obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h6)
          unfold table.Stop.at at hs; obtain rfl := Library.ok_inj hs
          exact ⟨a4, hdst⟩

theorem glue_table_find_made_v4_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index)
    (a4 : Array U8 4#usize) (hdst : seen.destination = .V4 a4) :
    Bounded (Counted.table.Table.find portRoom routeRoom t from_ true seen)
      (350 + 254 * (portsIn t.ports).length + 42 * (routesIn t.routes).length) := by
  have hc : 1 + Counted.table.Stop.at.cost + Counted.table.leads_to.cost +
      Counted.table.Stop.unreached.cost ≤ 24 := by cost_norm; omega
  have htail : ∀ (st : table.Stop) (b4 : Array U8 4#usize), st.address = .V4 b4 →
      Bounded (
        _root_.Counted.C.bind (Counted.table.Table.way portRoom routeRoom t from_ true st.address) fun w =>
          match w with
          | table.Way.Hop hop =>
            _root_.Counted.C.bind (Counted.table.leads_to hop st.address) fun b =>
              if (st.is_strict && st.is_followed) && (¬ b) then
                _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                  _root_.Counted.C.pure (core.result.Result.Err f)
              else _root_.Counted.C.pure (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
          | table.Way.NoRoute =>
            _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
              _root_.Counted.C.pure (core.result.Result.Err f)
          | table.Way.Never =>
            _root_.Counted.C.pure (core.result.Result.Err (table.Fate.Drop table.End.Unrouted)))
        ((296 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) +
          Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
    intro st b4 hst
    refine Bounded.bind_sub (hst ▸ table_way_v4_indexed_work hPorts hRoutes t from_ true b4 hidx) (fun w _ _ => ?_) (by omega)
    cases w with
    | Hop hop =>
      refine Bounded.bind_sub (Counted.table.leads_to.bounded hop st.address) (fun _ _ _ => ?_) (by omega)
      refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | NoRoute =>
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | Never => exact Bounded.pure_le _ _
  have hat_v4 : ∀ st cst, (Counted.table.Stop.at seen.destination).run = ok (st, cst) → st.address = .V4 a4 := by
    intro st cst hrun
    have hnat := (Counted.table.Stop.at.erase seen.destination st).mpr ⟨cst, hrun⟩
    unfold table.Stop.at at hnat; obtain rfl := Library.ok_inj hnat; exact hdst
  unfold Counted.table.Table.find
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host =>
    cases seen.fault with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      exact Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st cst hst => (htail st a4 (hat_v4 st cst hst)).mono (by omega)) (by omega)
  | Port _ =>
    simp only [↓reduceIte]
    cases seen.fault with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      exact Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st cst hst => (htail st a4 (hat_v4 st cst hst)).mono (by omega)) (by omega)

theorem glue_table_find_made_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.find portRoom routeRoom t from_ true seen)
      (1608 + 254 * (portsIn t.ports).length + 42 * (routesIn t.routes).length) := by
  have hw := fun a => table_way_indexed_work hPorts hRoutes t from_ true a hidx
  have hc : 1 + Counted.table.Stop.at.cost + Counted.table.leads_to.cost +
      Counted.table.Stop.unreached.cost ≤ 24 := by cost_norm; omega
  have htail : ∀ st : table.Stop,
      Bounded (
        _root_.Counted.C.bind (Counted.table.Table.way portRoom routeRoom t from_ true st.address) fun w =>
          match w with
          | table.Way.Hop hop =>
            _root_.Counted.C.bind (Counted.table.leads_to hop st.address) fun b =>
              if (st.is_strict && st.is_followed) && (¬ b) then
                _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                  _root_.Counted.C.pure (core.result.Result.Err f)
              else _root_.Counted.C.pure (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
          | table.Way.NoRoute =>
            _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
              _root_.Counted.C.pure (core.result.Result.Err f)
          | table.Way.Never =>
            _root_.Counted.C.pure (core.result.Result.Err (table.Fate.Drop table.End.Unrouted)))
        ((1554 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) +
          Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
    intro st
    refine Bounded.bind_sub (hw st.address) (fun w _ _ => ?_) (by omega)
    cases w with
    | Hop hop =>
      refine Bounded.bind_sub (Counted.table.leads_to.bounded hop st.address) (fun _ _ _ => ?_) (by omega)
      refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | NoRoute =>
      exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    | Never => exact Bounded.pure_le _ _
  unfold Counted.table.Table.find
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases from_ with
  | Host =>
    cases seen.fault with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      exact Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st _ _ => (htail st).mono (by omega)) (by omega)
  | Port _ =>
    simp only [↓reduceIte]
    cases seen.fault with
    | some _ => exact Bounded.pure_le _ _
    | none =>
      exact Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st _ _ => (htail st).mono (by omega)) (by omega)

theorem glue_table_find_v4_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index)
    (a4 : Array U8 4#usize) (hdst : seen.destination = .V4 a4) :
    Bounded (Counted.table.Table.find portRoom routeRoom t from_ false seen)
      (if seen.is_plain
       then 420 + 343 * (portsIn t.ports).length + 42 * (routesIn t.routes).length
       else 2620 + 1233 * (portsIn t.ports).length + 42 * (routesIn t.routes).length) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have hc : 2 + Counted.table.Stop.at.cost + Counted.table.leads_to.cost +
      Counted.table.Stop.unreached.cost ≤ 24 := by cost_norm; omega
  have hc_lu : Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost ≤ 16 := by
    cost_norm; omega
  cases hf : seen.fault with
  | some oct =>
    unfold Counted.table.Table.find
    refine Bounded.bind_tick_sub ?_ (by split <;> omega)
    cases from_ with
    | Host => rw [hf]; exact Bounded.pure_le _ _
    | Port p =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by split <;> omega)
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports (.Port p) seen.source)
        (fun b _ _ => ?_) (by split <;> omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hf]; exact Bounded.pure_le _ _
  | none =>
    have hstop := glue_table_stop_v4_work portRoom routeRoom portsIn hPorts t from_ seen hvalid hf
    unfold Counted.table.Table.find
    have htail : ∀ (st : table.Stop) (b4 : Array U8 4#usize), st.address = .V4 b4 →
        Bounded (
          _root_.Counted.C.bind (Counted.table.Table.way portRoom routeRoom t from_ false st.address) fun w =>
            match w with
            | table.Way.Hop hop =>
              _root_.Counted.C.bind (Counted.table.leads_to hop st.address) fun b =>
                if (st.is_strict && st.is_followed) && (¬ b) then
                  _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                    _root_.Counted.C.pure (core.result.Result.Err f)
                else _root_.Counted.C.pure (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
            | table.Way.NoRoute =>
              _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                _root_.Counted.C.pure (core.result.Result.Err f)
            | table.Way.Never =>
              _root_.Counted.C.pure (core.result.Result.Err (table.Fate.Drop table.End.Unrouted)))
          ((296 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) +
            Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
      intro st b4 hst
      refine Bounded.bind_sub (hst ▸ table_way_v4_indexed_work hPorts hRoutes t from_ false b4 hidx) (fun w _ _ => ?_) (by omega)
      cases w with
      | Hop hop =>
        refine Bounded.bind_sub (Counted.table.leads_to.bounded hop st.address) (fun _ _ _ => ?_) (by omega)
        refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
        exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | NoRoute =>
        exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | Never => exact Bounded.pure_le _ _
    refine Bounded.bind_tick_sub ?_ (by split <;> omega)
    cases from_ with
    | Host =>
      rw [hf]
      refine Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination) (fun st cst hst => ?_) (by split <;> omega)
      have haddr : st.address = .V4 a4 := by
        have hnat := (Counted.table.Stop.at.erase seen.destination st).mpr ⟨cst, hst⟩
        unfold table.Stop.at at hnat; obtain rfl := Library.ok_inj hnat; exact hdst
      exact (htail st a4 haddr).mono (by split <;> omega)
    | Port p =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by split <;> omega)
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports (.Port p) seen.source)
        (fun b _ _ => ?_) (by split <;> omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hf]
        refine Bounded.bind_sub hstop (fun r cr hr => ?_) (by split <;> omega)
        refine Bounded.bind_lift fun cf hcf => ?_
        cases r with
        | Err f =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
          subst hcf; exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Ok val =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch, ok.injEq] at hcf
          subst hcf
          have hstopNat := (Counted.table.Table.stop.erase portRoom routeRoom t (.Port p) seen (.Ok val)).mpr ⟨cr, hr⟩
          obtain ⟨b4, hb4⟩ := table_stop_v4 portRoom routeRoom hdst hstopNat
          exact (htail val b4 hb4).mono (by split <;> omega)

theorem glue_table_find_work (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn)
    (t : table.Table Ports Routes) (from_ : rules.Origin) (seen : header.Seen)
    (hvalid : Effect.Header.ValidSeen seen)
    (hidx : Work.IndexBitsLe (routesIn t.routes).length t.index) :
    Bounded (Counted.table.Table.find portRoom routeRoom t from_ false seen)
      (if seen.is_plain
       then 1678 + 343 * (portsIn t.ports).length + 42 * (routesIn t.routes).length
       else 3878 + 1233 * (portsIn t.ports).length + 42 * (routesIn t.routes).length) := by
  obtain ⟨ports, hall, _, hplen, _⟩ := Room.all_spec hPorts t.ports
  have hc : 2 + Counted.table.Stop.at.cost + Counted.table.leads_to.cost +
      Counted.table.Stop.unreached.cost ≤ 24 := by cost_norm; omega
  have hc_lu : Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost ≤ 16 := by
    cost_norm; omega
  have hway := fun a => table_way_indexed_work hPorts hRoutes t from_ false a hidx
  cases hf : seen.fault with
  | some oct =>
    unfold Counted.table.Table.find
    refine Bounded.bind_tick_sub ?_ (by split <;> omega)
    cases from_ with
    | Host => rw [hf]; exact Bounded.pure_le _ _
    | Port p =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by split <;> omega)
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports (.Port p) seen.source)
        (fun b _ _ => ?_) (by split <;> omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false => simp only [Bool.false_eq_true, ↓reduceIte, hf]; exact Bounded.pure_le _ _
  | none =>
    have hstop := glue_table_stop_v4_work portRoom routeRoom portsIn hPorts t from_ seen hvalid hf
    unfold Counted.table.Table.find
    have htail : ∀ st : table.Stop,
        Bounded (
          _root_.Counted.C.bind (Counted.table.Table.way portRoom routeRoom t from_ false st.address) fun w =>
            match w with
            | table.Way.Hop hop =>
              _root_.Counted.C.bind (Counted.table.leads_to hop st.address) fun b =>
                if (st.is_strict && st.is_followed) && (¬ b) then
                  _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                    _root_.Counted.C.pure (core.result.Result.Err f)
                else _root_.Counted.C.pure (core.result.Result.Ok ({ stop := st.address, hop } : table.Found))
            | table.Way.NoRoute =>
              _root_.Counted.C.bind (Counted.table.Stop.unreached st) fun f =>
                _root_.Counted.C.pure (core.result.Result.Err f)
            | table.Way.Never =>
              _root_.Counted.C.pure (core.result.Result.Err (table.Fate.Drop table.End.Unrouted)))
          ((1554 + 42 * (routesIn t.routes).length + 254 * (portsIn t.ports).length) +
            Counted.table.leads_to.cost + Counted.table.Stop.unreached.cost) := by
      intro st
      refine Bounded.bind_sub (hway st.address) (fun w _ _ => ?_) (by omega)
      cases w with
      | Hop hop =>
        refine Bounded.bind_sub (Counted.table.leads_to.bounded hop st.address) (fun _ _ _ => ?_) (by omega)
        refine Bounded.ite_same (fun _ => ?_) (fun _ => Bounded.pure_le _ _)
        exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | NoRoute =>
        exact Bounded.bind_sub (Counted.table.Stop.unreached.bounded st) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      | Never => exact Bounded.pure_le _ _
    refine Bounded.bind_tick_sub ?_ (by split <;> omega)
    cases from_ with
    | Host =>
      rw [hf]
      exact Bounded.bind_sub (Counted.table.Stop.at.bounded seen.destination)
        (fun st _ _ => (htail st).mono (by split <;> omega)) (by split <;> omega)
    | Port p =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine Bounded.storage_known_sub hall ?_ (by split <;> omega)
      refine Bounded.bind_sub (hplen ▸ glue_owns_le ports (.Port p) seen.source)
        (fun b _ _ => ?_) (by split <;> omega)
      cases b with
      | true => exact Bounded.pure_le _ _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hf]
        refine Bounded.bind_sub hstop (fun r _ _ => ?_) (by split <;> omega)
        refine Bounded.bind_lift fun cf _ => ?_
        cases cf with
        | Break _ => exact (Bounded.liftT _).mono (Nat.zero_le _)
        | Continue val => exact (htail val).mono (by split <;> omega)

end GlueTableBase

end RouterProofs.Top
