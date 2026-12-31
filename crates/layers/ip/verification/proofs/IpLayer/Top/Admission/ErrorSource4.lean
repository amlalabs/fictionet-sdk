import IpLayer.Top.Admission.Reads

/-! An IPv4 destination the host takes as its own is an address it sends from, and
the address `source_for_error4` picks is that one or one the host holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}

/-- A place of the address table below its count holds an address the host sends from. -/
theorem IpAdmissionReads.holds4_of_place (reads : IpAdmissionReads mem host view)
    {slice : Slice Cidr4} {at_ : Usize} {cidr : Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (active : at_ < host.v4_len) (found : Slice.index_usize slice at_ = ok cidr) :
    view.holds4 cidr.address = true := by
  obtain ⟨_, ran, fits, same⟩ := reads.addresses4
  obtain rfl := Library.ok_inj (read.symm.trans ran)
  have below : at_.val < host.v4_len.val := active
  have inside : at_.val < slice.val.length := Nat.lt_of_lt_of_le below fits
  obtain ⟨_, again, value⟩ := ok_of_spec (Slice.index_usize_spec slice at_ inside)
  obtain rfl := Library.ok_inj (found.symm.trans again)
  have member : cidr ∈ view.addresses4 := by
    rw [same, value]
    exact List.mem_iff_getElem.mpr ⟨at_.val, by rw [List.length_take]; omega, by
      rw [List.getElem_take]⟩
  exact List.any_eq_true.mpr ⟨cidr, member, decide_eq_true rfl⟩

private theorem cursor_step {cursor stop next : Usize} (active : cursor < stop)
    (stepped : cursor + 1#usize = ok next) : stop.val - next.val < stop.val - cursor.val := by
  have below : cursor.val < stop.val := active
  have sum := UScalar.add_equiv cursor 1#usize
  rw [stepped] at sum
  have one : (1#usize : Usize).val = 1 := rfl
  have := sum.2.1
  omega

private theorem source_for_error4_loop_sends (reads : IpAdmissionReads mem host view)
    {source destination picked : U32} {slice : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref host.v4 = ok slice)
    (picks : U32 → Prop) (ours : picks destination)
    (place : ∀ address, view.holds4 address = true → picks address) :
    ∀ (fuel : Nat) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      v4.source_for_error4_loop mem host.config host.v4 host.v4_len
        host.v6 host.v6_len host.last4 host.last6 host.limit host.limit4
        host.icmp host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now
        host.last4_until host.last6_until host.routes4 host.routes6
        host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos
        host.redirect4_set host.redirect4_gw host.redirect4_router host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries host.has_pmtu4
        host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six
        host.acquiring4 host.pmtu4 host.address_limits host.route_limits destination source
        slice cursor = ok picked →
      picks picked := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro cursor enough run
    rw [v4.source_for_error4_loop.eq_def] at run
    split at run
    · rename_i active
      obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
      obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
      dsimp only at run
      split at run
      · rw [← Library.ok_inj run]; exact place _ (reads.holds4_of_place read active found)
      · obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
        exact ih _ (Nat.lt_of_lt_of_le (cursor_step active stepped) enough) next (Nat.le_refl _) run
    · rw [← Library.ok_inj run]; exact ours

/-- The source of an IPv4 Time Exceeded is the destination or an address held. -/
theorem IpAdmissionReads.source_for_error4_picks (reads : IpAdmissionReads mem host view)
    {source destination picked : U32}
    (run : v4.source_for_error4 mem host destination source = ok picked) :
    picked = destination ∨ view.holds4 picked = true := by
  unfold v4.source_for_error4 at run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  dsimp only at run
  split at run
  · exact .inl (Library.ok_inj run).symm
  · obtain ⟨slice, read, run⟩ := Library.bind_ok_inv run
    exact source_for_error4_loop_sends reads read
      (fun address => address = destination ∨ view.holds4 address = true) (.inl rfl)
      (fun _ held => .inr held) _ 0#usize (Nat.le_refl _) run

/-- The next hop the host uses now, as an address. -/
theorem IpAdmissionReads.next_hop4_for_run (reads : IpAdmissionReads mem host view) (source destination : U32)
    (tos : U8) : Host.next_hop4_for mem host source destination tos =
      ok ((view.nextHop4 host.now source destination tos).map fun gateway => .V4 (core.num.U32.to_be_bytes gateway)) := by
  unfold Host.next_hop4_for
  rw [reads.next_hop4_run, bind_ok]
  cases view.nextHop4 host.now source destination tos with
  | none => rfl
  | some router => simp only [(addrOf_v4 router).1, bind_ok]; rfl

/-- `source_for_error4` always answers: the destination asked, or an address held. -/
theorem IpAdmissionReads.source_for_error4_run (reads : IpAdmissionReads mem host view) (destination source : U32) :
    ∃ picked, v4.source_for_error4 mem host destination source = ok picked ∧
      (picked = destination ∨ view.holds4 picked = true) := by
  have hop (origin : U32) : ∃ answer, Host.next_hop4_for mem host origin source 0#u8 = ok answer :=
    ⟨_, reads.next_hop4_for_run origin source 0#u8⟩
  suffices ∃ picked, v4.source_for_error4 mem host destination source = ok picked from
    this.imp fun _ run => ⟨run, reads.source_for_error4_picks run⟩
  obtain ⟨slice, read, fits, _⟩ := reads.addresses4
  have walk : ∀ (fuel : Nat) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      ∃ picked, v4.source_for_error4_loop mem host.config host.v4 host.v4_len
        host.v6 host.v6_len host.last4 host.last6 host.limit host.limit4
        host.icmp host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now
        host.last4_until host.last6_until host.routes4 host.routes6
        host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos
        host.redirect4_set host.redirect4_gw host.redirect4_router host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries host.has_pmtu4
        host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six
        host.acquiring4 host.pmtu4 host.address_limits host.route_limits destination source
        slice cursor = ok picked := by
    intro fuel
    induction fuel with
    | zero =>
      intro cursor enough
      rw [v4.source_for_error4_loop.eq_def]
      exact ⟨destination, by rw [ite_eq_right (show ¬ cursor < host.v4_len by scalar_tac)]⟩
    | succ fuel ih =>
      intro cursor enough
      rw [v4.source_for_error4_loop.eq_def]
      by_cases active : cursor < host.v4_len
      · obtain ⟨cidr, found, _⟩ := ok_of_spec (Slice.index_usize_spec slice cursor (by scalar_tac))
        obtain ⟨answer, asked⟩ := hop cidr.address
        obtain ⟨next, stepped, after⟩ := ok_of_spec (Usize.add_spec (x := cursor) (y := 1#usize) (by scalar_tac))
        rw [ite_eq_left active, found, bind_ok]
        change ∃ picked, (do let o ← Host.next_hop4_for mem host cidr.address source 0#u8; _) = ok picked
        rw [asked, bind_ok]
        cases answer with
        | some _ => exact ⟨cidr.address, rfl⟩
        | none =>
          obtain ⟨picked, run⟩ := ih next (by scalar_tac)
          exact ⟨picked, by simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepped, bind_ok]; exact run⟩
      · exact ⟨destination, by rw [ite_eq_right active]⟩
  obtain ⟨answer, asked⟩ := hop destination
  unfold v4.source_for_error4
  rw [asked, bind_ok]
  cases answer with
  | some _ => exact ⟨destination, rfl⟩
  | none =>
    obtain ⟨picked, run⟩ := walk _ 0#usize (Nat.le_refl _)
    exact ⟨picked, by simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, read, bind_ok]; exact run⟩

private theorem source_for_error4_loop_silent (reads : IpAdmissionReads mem host view)
    {source destination picked : U32} {slice : Slice Cidr4}
    (none_ : view.nextHop4 host.now picked source 0#u8 = none) :
    ∀ (fuel : Nat) (cursor : Usize), host.v4_len.val - cursor.val ≤ fuel →
      v4.source_for_error4_loop mem host.config host.v4 host.v4_len
        host.v6 host.v6_len host.last4 host.last6 host.limit host.limit4
        host.icmp host.payload_max host.routes4_len host.routes6_len host.default4 host.default6 host.now
        host.last4_until host.last6_until host.routes4 host.routes6
        host.want_wake host.redirect4_src host.redirect4_dst host.redirect4_tos
        host.redirect4_set host.redirect4_gw host.redirect4_router host.groups4_len host.groups6_len
        host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries host.has_pmtu4
        host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six
        host.acquiring4 host.pmtu4 host.address_limits host.route_limits destination source
        slice cursor = ok picked →
      ∀ i (inside : i < slice.val.length), cursor.val ≤ i → i < host.v4_len.val →
        view.nextHop4 host.now (slice.val[i]'inside).address source 0#u8 = none := by
  intro fuel
  induction fuel with
  | zero => intro cursor enough _ i _ from_ to_; omega
  | succ fuel ih =>
    intro cursor enough run i inside from_ to_
    rw [v4.source_for_error4_loop.eq_def] at run
    have active : cursor < host.v4_len := by scalar_tac
    rw [ite_eq_left active] at run
    obtain ⟨cidr, found, run⟩ := Library.bind_ok_inv run
    obtain ⟨cidr', found', value⟩ := ok_of_spec (Slice.index_usize_spec slice cursor (by scalar_tac))
    cases Library.ok_inj (found.symm.trans found')
    change (do let o ← Host.next_hop4_for mem host cidr.address source 0#u8; _) = ok picked at run
    unfold Host.next_hop4_for at run
    rw [reads.next_hop4_run, bind_ok] at run
    cases hop : view.nextHop4 host.now cidr.address source 0#u8 with
    | some router =>
      rw [hop] at run
      simp only [(addrOf_v4 router).1, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, ok.injEq] at run
      rw [run, none_] at hop; cases hop
    | none =>
      rw [hop] at run
      simp only [bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
      obtain ⟨next, stepped, run⟩ := Library.bind_ok_inv run
      have after : next.val = cursor.val + 1 := by
        have := UScalar.add_equiv cursor 1#usize; rw [stepped] at this; simpa using this.2.1
      rcases Nat.eq_or_lt_of_le from_ with same | later
      · subst same; rw [← value]; exact hop
      · exact ih next (by omega) run i inside (by omega) to_

/-- The destination asked is picked when the host has a next hop from it. -/
theorem IpAdmissionReads.source_for_error4_own (reads : IpAdmissionReads mem host view)
    {source destination picked router : U32} (run : v4.source_for_error4 mem host destination source = ok picked)
    (hop : view.nextHop4 host.now destination source 0#u8 = some router) : picked = destination := by
  unfold v4.source_for_error4 Host.next_hop4_for at run
  rw [reads.next_hop4_run, bind_ok, hop] at run
  simp only [(addrOf_v4 router).1, bind_ok, core.option.Option.is_some, Option.isSome_some, ↓reduceIte, ok.injEq] at run
  exact run.symm

/-- If the source it picks has no next hop, then neither the destination asked nor any address
held has one. -/
theorem IpAdmissionReads.source_for_error4_silent (reads : IpAdmissionReads mem host view)
    {source destination picked : U32} (run : v4.source_for_error4 mem host destination source = ok picked)
    (none_ : view.nextHop4 host.now picked source 0#u8 = none) (from_ : U32)
    (which : from_ = destination ∨ view.holds4 from_ = true) :
    view.nextHop4 host.now from_ source 0#u8 = none := by
  cases hop : view.nextHop4 host.now destination source 0#u8 with
  | some router => rw [reads.source_for_error4_own run hop, hop] at none_; cases none_
  | none =>
    rcases which with rfl | holds
    · exact hop
    unfold v4.source_for_error4 Host.next_hop4_for at run
    rw [reads.next_hop4_run, bind_ok, hop] at run
    simp only [bind_ok, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at run
    obtain ⟨slice, read, run⟩ := Library.bind_ok_inv run
    obtain ⟨slice', read', fits, listed⟩ := reads.addresses4
    cases Library.ok_inj (read.symm.trans read')
    unfold IpAdmissionView.holds4 at holds
    rw [listed, List.any_eq_true] at holds
    obtain ⟨cidr, inside, same⟩ := holds
    obtain ⟨i, low, is⟩ := List.getElem_of_mem inside
    rw [List.length_take] at low
    have := source_for_error4_loop_silent reads none_ _ 0#usize (Nat.le_refl _) run i (by omega) (Nat.zero_le _) (by omega)
    rw [List.getElem_take] at is
    rw [is, of_decide_eq_true same] at this
    exact this

end IpLayerTop
