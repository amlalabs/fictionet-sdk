import IpLayer.Lemmas.Build
import CodecMeaning

/-! # The room `Ip::build` leaves in IP's IPv6 address table

`build_add6_room`: after `Ip::build` installs its IPv6 addresses, the table holds no more than its
limit (`Host::add6` adds one only below it), and the limit is the one the arenas set
(`build_group4_limits`, `build_group6_limits`: joining groups keeps it). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerSend

set_option autoImplicit false

namespace IpLayerBuild

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem join_group4_limits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g : U32) {b : Bool}
    {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Host.join_group4 mem h g = ok (b, h')) :
    h'.address_limits = h.address_limits := by
  unfold Host.join_group4 at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨b1, s1, i⟩, -, run⟩ := CodecMeaning.bind_eq_ok run
  rw [← (Library.ok_pair_inj run).2]

theorem join_group6_limits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (g : U128) {b : Bool}
    {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Host.join_group6 mem h g = ok (b, h')) :
    h'.address_limits = h.address_limits := by
  unfold Host.join_group6 at run
  simp only [lift, bind_ok] at run
  obtain ⟨⟨b1, s1, i⟩, -, run⟩ := CodecMeaning.bind_eq_ok run
  rw [← (Library.ok_pair_inj run).2]

theorem build_group4_limits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {groups4 : Slice U32} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {i : Usize}
    (run : IpEffect.BuildGroup4Run mem groups4 ip ok1 i ip' ok') :
    ip'.host.address_limits = ip.host.address_limits := by
  induction run with
  | done _ => rfl
  | step _ _ _ join _ _ ih => exact ih.trans (join_group4_limits mem _ _ join)

theorem build_group6_limits (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    {groups6 : Slice U128} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {i : Usize}
    (run : IpEffect.BuildGroup6Run mem groups6 ip ok1 i ip' ok') :
    ip'.host.address_limits = ip.host.address_limits := by
  induction run with
  | done _ => rfl
  | step _ _ _ join _ _ ih => exact ih.trans (join_group6_limits mem _ _ join)

theorem add6_room (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Cidr6) {b : Bool}
    {h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (run : Host.add6 mem h c = ok (b, h'))
    (s6 : Slice Cidr6) (hs6 : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6)
    (room : h.v6_len.val ≤ h.address_limits.2.val) :
    h'.address_limits = h.address_limits ∧ h'.v6_len.val ≤ h'.address_limits.2.val := by
  obtain ⟨back, hmut, _⟩ := hlaws.mut6 h.v6 s6 hs6
  obtain ⟨valid, hvalid, _⟩ := ok_of_spec (addrs_valid_spec mem (Array.to_slice (Std.Array.empty Cidr4))
    (Array.to_slice (Array.make 1#usize [c])))
  rw [IpEffect.add6_eq, hvalid, bind_ok] at run
  cases valid with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨-, rfl⟩ := run
    exact ⟨rfl, room⟩
  | true =>
    simp only [↓reduceIte] at run
    rw [hmut, bind_ok] at run
    change (if (decide (h.v6_len >= Slice.len s6) ||
        decide (h.v6_len >= h.address_limits.snd)) = true then _ else _) = _ at run
    by_cases full : (decide (h.v6_len >= Slice.len s6) ||
        decide (h.v6_len >= h.address_limits.snd)) = true
    · simp only [full, ↓reduceIte, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl⟩ := run
      exact ⟨rfl, room⟩
    · simp only [full, Bool.false_eq_true, ↓reduceIte] at run
      have hlt : h.v6_len.val < s6.length := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at full
        scalar_tac
      have hlim : h.v6_len.val < h.address_limits.2.val := by
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at full
        scalar_tac
      obtain ⟨s6', hupd, -⟩ := ok_of_spec (Slice.update_spec s6 h.v6_len c hlt)
      have hadd_spec : h.v6_len + 1#usize ⦃ i1 => i1.val = h.v6_len.val + 1 ⦄ := by
        step as ⟨i1, hi1⟩; omega
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec hadd_spec
      rw [hupd, bind_ok, hi1, bind_ok, ok.injEq, Prod.mk.injEq] at run
      obtain ⟨-, rfl⟩ := run
      refine ⟨rfl, ?_⟩
      show i1.val ≤ h.address_limits.2.val
      omega

theorem build_add6_room (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (hlaws : MemLaws mem)
    {addrs6 : Slice Cidr6} {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ok1 ok' : Bool} {i : Usize}
    (run : IpEffect.BuildAdd6Run mem addrs6 ip ok1 i ip' ok') :
    (∃ s6, mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 = ok s6 ∧
      ip.host.v6_len.val ≤ s6.length) →
    ip.host.v6_len.val ≤ ip.host.address_limits.2.val →
    ip'.host.address_limits = ip.host.address_limits ∧
      ip'.host.v6_len.val ≤ ip'.host.address_limits.2.val := by
  induction run with
  | done _ => exact fun _ room => ⟨rfl, room⟩
  | @step ip ipFinal h ok1 okFinal added i iNext c below entered index add next rest ih =>
    rintro ⟨s6, hs6, fits⟩ room
    obtain ⟨same, room'⟩ := add6_room mem hlaws ip.host c add s6 hs6 room
    obtain ⟨b, h2, post⟩ := host_add6_readback_spec mem hlaws ip.host (s6.val.take ip.host.v6_len.val) c
      ⟨s6, hs6, fits, rfl⟩
    have e := Library.ok_pair_inj (add.symm.trans post.run)
    obtain ⟨rfl, rfl⟩ := e
    have readable : ∃ s6', mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok s6' ∧
        h.v6_len.val ≤ s6'.length := by
      cases added with
      | true =>
        obtain ⟨s6', r, l, -⟩ := post.frame.added rfl
        exact ⟨s6', r, l⟩
      | false =>
        obtain ⟨s6', r, t⟩ := post.readback rfl
        have lenEq := post.frame.refused_len rfl
        refine ⟨s6', r, ?_⟩
        have l := congrArg List.length t
        simp only [List.length_take] at l
        have lv : h.v6_len.val = ip.host.v6_len.val := by rw [lenEq]
        have : s6.val.length = s6.length := rfl
        have : s6'.val.length = s6'.length := rfl
        omega
    obtain ⟨e1, e2⟩ := ih readable room'
    exact ⟨e1.trans same, e2⟩

end IpLayerBuild
