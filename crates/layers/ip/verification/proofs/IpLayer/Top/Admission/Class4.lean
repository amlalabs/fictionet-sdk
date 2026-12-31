import IpLayer.Lemmas.V4.Base.V4IcmpWriteOk
import IpLayer.Top.Admission.Takes

/-! How an IPv4 datagram stands to a host with `any_ip` on or off. With it on, only one
answer changes: a datagram the host would discard for its destination alone is its own when
it takes the destination in, unless it came as a link broadcast. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

open scoped Classical

/-- The walk over the addresses with `any_ip` at its own setting, from the one with it off. -/
private theorem addressed4_from_loop_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {taken : Bool} {destination : U32}
    (ours : v4.Host.any_ip_ours4 mem host destination = ok taken)
    (setting : host.config.any_ip = false → taken = false)
    (source : U32) (link : fictionet_interface_packets.LinkCast) (own : Bool)
    (addresses : Slice Cidr4) (fits : host.v4_len.val ≤ addresses.length) :
    ∀ (n : Nat) (at_ : Usize) (cast answer : v4.Cast4), host.v4_len.val - at_.val ≤ n →
      v4.Host.addressed4_from_loop mem { host.config with any_ip := false } host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits source destination link own cast addresses at_ = ok answer →
      v4.Host.addressed4_from_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits source destination link own cast addresses at_ =
      ok (if answer = .Not ∧ taken = true ∧ link ≠ .Broadcast ∧
          ¬ ∃ e ∈ (addresses.val.take host.v4_len.val).drop at_.val,
            PrefixRejects4 own source e then .Ours else answer) := by
  have last (at_ : Usize) (cast answer : v4.Cast4) (done : ¬ at_ < host.v4_len)
      (none_ : (addresses.val.take host.v4_len.val).drop at_.val = []) :
      v4.Host.addressed4_from_loop mem { host.config with any_ip := false } host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits source destination link own cast addresses at_ = ok answer →
      v4.Host.addressed4_from_loop mem host.config host.v4 host.v4_len host.v6 host.v6_len
        host.last4 host.last6 host.limit host.limit4 host.icmp host.payload_max host.routes4_len
        host.routes6_len host.default4 host.default6 host.now host.last4_until host.last6_until host.routes4 host.routes6 host.want_wake
        host.redirect4_src host.redirect4_dst host.redirect4_tos host.redirect4_set host.redirect4_gw host.redirect4_router
        host.groups4_len host.groups6_len host.groups4 host.groups6 host.reports host.pmtu6 host.path_mtu_entries
        host.has_pmtu4 host.has_pmtu6 host.ident4 host.ident6 host.link_mtu6 host.six host.acquiring4
        host.pmtu4 host.address_limits host.route_limits source destination link own cast addresses at_ =
      ok (if answer = .Not ∧ taken = true ∧ link ≠ .Broadcast ∧
          ¬ ∃ e ∈ (addresses.val.take host.v4_len.val).drop at_.val,
            PrefixRejects4 own source e then .Ours else answer) := by
    intro run
    rw [v4.Host.addressed4_from_loop.eq_def] at run ⊢
    simp only [done, ↓reduceIte, host_of_fields, host_of_fields_off, none_, List.not_mem_nil, false_and,
      exists_false, not_false_eq_true, and_true] at run ⊢
    cases cast with
    | Ours => cases link <;> simp at run ⊢ <;> subst run <;> simp
    | Broadcast | Multicast | Acquiring => simp at run ⊢; subst run; simp
    | Not =>
      simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at run ⊢
      obtain ⟨top, shifted, run⟩ := Library.bind_ok_inv run
      rw [shifted, bind_ok]
      have same : Host.has_group4 mem (anyIpOff host) destination = Host.has_group4 mem host destination := rfl
      have setting' : host.config.any_ip = false ∨ host.config.any_ip = true := by cases host.config.any_ip <;> simp
      split at run
      · rename_i group
        rw [ite_eq_left group]
        obtain ⟨joined, member, run⟩ := Library.bind_ok_inv run
        rw [← same, member, bind_ok]
        cases joined with
        | true => simp at run ⊢; subst run; simp
        | false =>
          simp at run; subst run
          rcases setting' with off | on
          · simp [off, setting off]
          · cases link <;> simp [on, ours] <;> cases taken <;> simp
      · rename_i group
        rw [ite_eq_right group]
        simp at run; subst run
        rcases setting' with off | on
        · simp [off, setting off]
        · cases link <;> simp [on, ours] <;> cases taken <;> simp
  intro n
  induction n with
  | zero =>
    intro at_ cast answer bound run
    have none_ : (addresses.val.take host.v4_len.val).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le; rw [List.length_take]; scalar_tac
    exact last at_ cast answer (by scalar_tac) none_ run
  | succ n ih =>
    intro at_ cast answer bound run
    by_cases more : at_ < host.v4_len
    · rw [v4.Host.addressed4_from_loop.eq_def] at run ⊢
      simp only [more, ↓reduceIte] at run ⊢
      have inside : at_.val < addresses.val.length := by
        have := fits; simp only [Slice.length] at this; scalar_tac
      obtain ⟨cidr, read, run⟩ := Library.bind_ok_inv run
      obtain ⟨allowed, test, run⟩ := Library.bind_ok_inv run
      have cidr_ : cidr = addresses.val[at_.val] := by
        obtain ⟨_, read', same⟩ := ok_of_spec (Slice.index_usize_spec addresses at_ inside)
        obtain rfl := Library.ok_inj (read.symm.trans read'); simpa using same
      have rest : (addresses.val.take host.v4_len.val).drop at_.val =
          cidr :: (addresses.val.take host.v4_len.val).drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_take]; scalar_tac), List.getElem_take, cidr_]
      have meaning : allowed = if PrefixRejects4 own source cidr then false else true := by
        obtain ⟨_, test', same⟩ := ok_of_spec (source_allowed_by_prefix4_spec cidr source own)
        obtain rfl := Library.ok_inj (test.symm.trans test'); exact same
      rw [read, bind_ok, test, bind_ok, rest]
      by_cases rejected : PrefixRejects4 own source cidr
      · rw [ite_eq_left rejected] at meaning
        subst meaning
        cases Library.ok_inj run
        simp [rejected]
      · rw [ite_eq_right rejected] at meaning
        subst meaning
        obtain ⟨next, classified, run⟩ := Library.bind_ok_inv run
        obtain ⟨at1, step, run⟩ := Library.bind_ok_inv run
        have at1_ : at1.val = at_.val + 1 := by
          obtain ⟨_, step', same⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
          obtain rfl := Library.ok_inj (step.symm.trans step'); simpa using same
        simp only [↓reduceIte, classified, bind_ok, step]
        rw [ih at1 next answer (by scalar_tac) run, at1_]
        simp [rejected]
    · have none_ : (addresses.val.take host.v4_len.val).drop at_.val = [] := by
        apply List.drop_eq_nil_of_le; rw [List.length_take]; scalar_tac
      exact last at_ cast answer more none_ run

/-- `v4::Host::addressed4_from` at either setting of `any_ip`. The addresses and groups are
valid ones, as `ConfigOk` says of the same settings with `any_ip` off. -/
theorem addressed4_from_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {mtu : Usize} {timeout : U64}
    (reads : IpAdmissionReads mem host view)
    (valid : ConfigOk { view.config with mtu, reassembly_timeout_ms := timeout, any_ip := false } view.addresses4 e6 g4 g6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (source destination : U32) (link : fictionet_interface_packets.LinkCast) (own : Bool) :
    v4.Host.addressed4_from mem host source destination link own = ok
      (if SrcBad4 view.addresses4 own source destination then .Not
       else if IsLocal4 view.addresses4 destination then final4F g4 destination .Ours link
       else if IsBcast4 view.addresses4 destination then .Broadcast
       else if IsGroup4 g4 destination then .Multicast
       else if view.takes4 destination = true ∧ link ≠ .Broadcast then .Ours
       else .Not) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨answer, old, meaning⟩ := ok_of_spec (addressed4_from_spec mem _ _ e6 g4 g6 valid (anyIpOff host) addresses
    readAddresses fits sameAddresses.symm groupsLen groups (fun a => IpLayerAnyIpOff.any_ip_ours4_off _ _ a rfl) source destination link own)
  have whole : v4.Host.addressed4_from mem host source destination link own = ok
      (if answer = .Not ∧ view.takes4 destination = true ∧ link ≠ .Broadcast ∧
        ¬ SrcBad4 view.addresses4 own source destination then .Ours else answer) := by
    unfold v4.Host.addressed4_from at old ⊢
    obtain ⟨a, shiftA, old⟩ := Library.bind_ok_inv old
    rw [IpEffect.broadcast_everywhere4_run, bind_ok] at old
    obtain ⟨b, shiftB, old⟩ := Library.bind_ok_inv old
    obtain ⟨c, shiftC, old⟩ := Library.bind_ok_inv old
    have a_ : a.val = source.val / 268435456 := by
      obtain ⟨_, run, same, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec source 28#i32 (by decide) (by decide))
      obtain rfl := Library.ok_inj (shiftA.symm.trans run); simpa [Nat.shiftRight_eq_div_pow] using same
    have b_ : b.val = source.val / 16777216 := by
      obtain ⟨_, run, same, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec source 24#i32 (by decide) (by decide))
      obtain rfl := Library.ok_inj (shiftB.symm.trans run); simpa [Nat.shiftRight_eq_div_pow] using same
    have c_ : c.val = destination.val / 16777216 := by
      obtain ⟨_, run, same, _⟩ := ok_of_spec (U32.ShiftRight_IScalar_spec destination 24#i32 (by decide) (by decide))
      obtain rfl := Library.ok_inj (shiftC.symm.trans run); simpa [Nat.shiftRight_eq_div_pow] using same
    rw [shiftA, bind_ok, IpEffect.broadcast_everywhere4_run, bind_ok, shiftB, bind_ok, shiftC, bind_ok]
    have never : (((a = 14#u32) || decide (IpEffect.BroadcastEverywhere4 source)) || (b = 127#u32)) || (c = 127#u32) ↔
        (source.val / 268435456 = 14 ∨ IpEffect.BroadcastEverywhere4 source) ∨ source.val / 16777216 = 127 ∨
          destination.val / 16777216 = 127 := by
      rw [← a_, ← b_, ← c_]
      simp only [Bool.or_eq_true, decide_eq_true_eq, or_assoc]
      refine or_congr ?_ (or_congr .rfl (or_congr ?_ ?_)) <;>
        exact ⟨fun h => by rw [h]; rfl, fun h => UScalar.eq_of_val_eq (by rw [h]; rfl)⟩
    split at old
    · rename_i bad
      have bad_ : SrcBad4 view.addresses4 own source destination := by
        rcases never.mp bad with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · exact .inr (.inr (.inl h))
      rw [ite_eq_left bad]
      cases Library.ok_inj old
      simp [bad_]
    · rename_i fine
      rw [ite_eq_right fine]
      obtain ⟨cast, start, old⟩ := Library.bind_ok_inv old
      obtain ⟨slice, read, old⟩ := Library.bind_ok_inv old
      obtain rfl := Library.ok_inj (readAddresses.symm.trans read)
      rw [start, bind_ok, readAddresses, bind_ok,
        addressed4_from_loop_any_ip (reads.takes4_run destination)
          (fun setting => IpAdmissionView.takes4_off (by rw [reads.config]; exact setting) destination)
          source link own addresses fits host.v4_len.val 0#usize cast answer (by simp) old]
      have rest : (∃ e ∈ (addresses.val.take host.v4_len.val).drop (0#usize : Usize).val,
            PrefixRejects4 own source e) ↔
          SrcBad4 view.addresses4 own source destination := by
        have fine_ := mt never.mpr fine
        simp only [not_or] at fine_
        simp [SrcBad4, sameAddresses, fine_.1.1, fine_.1.2, fine_.2.1, fine_.2.2]
      simp only [rest]
  rw [whole, meaning]
  by_cases bad : SrcBad4 view.addresses4 own source destination
  · simp [bad]
  by_cases held : IsLocal4 view.addresses4 destination
  · cases link <;> simp [bad, held, final4F]
  by_cases broadcast : IsBcast4 view.addresses4 destination
  · simp [bad, held, broadcast]
  by_cases group : IsGroup4 g4 destination
  · simp [bad, held, broadcast, group]
  · simp [bad, held, broadcast, group]

/-- `v4::Host::addressed4` at either setting of `any_ip`. -/
theorem addressed4_any_ip {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    {e6 : Addresses6} {g4 : List U32} {g6 : List U128} {mtu : Usize} {timeout : U64}
    (reads : IpAdmissionReads mem host view)
    (valid : ConfigOk { view.config with mtu, reassembly_timeout_ms := timeout, any_ip := false } view.addresses4 e6 g4 g6)
    (groupsLen : host.groups4_len.val ≤ 8) (groups : host.groups4.val.take host.groups4_len.val = g4)
    (source destination : U32) (link : fictionet_interface_packets.LinkCast) :
    v4.Host.addressed4 mem host source destination link = ok
      (if SrcBad4 view.addresses4 view.config.loopback source destination then .Not
       else if IsLocal4 view.addresses4 destination then final4F g4 destination .Ours link
       else if IsBcast4 view.addresses4 destination then .Broadcast
       else if IsGroup4 g4 destination then .Multicast
       else if view.takes4 destination = true ∧ link ≠ .Broadcast then .Ours
       else .Not) := by
  unfold v4.Host.addressed4
  rw [reads.config]
  exact addressed4_from_any_ip reads valid groupsLen groups source destination link host.config.loopback

end IpLayerTop
