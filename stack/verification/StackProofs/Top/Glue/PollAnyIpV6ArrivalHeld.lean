import StackProofs.Top.Glue.PollAnyIpV6ArrivalHost

/-! # An address taken in, read as one more address held

For the acceptance of one packet the wider host is the host that holds the address with a prefix of
128. The laws proved for a list of addresses held are used at that list. Such a host is not the
wider one for what it sends: its errors could go from the address. -/

open Aeneas Aeneas.Std Result
open fictionet_stack fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

/-- Such a host is still well configured, for calls that read neither its MTU nor `any_ip`. -/
theorem configOk_withTaken6 (ok_ : NativeConfigOk c e4 e6 g4 g6) {taken : TakenAddress}
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) :
    ConfigOk { c with mtu := 1280#usize, any_ip := false } e4 (withTaken6 e6 taken) g4 g6 where
  hop_limit_pos := ok_.hop_limit_pos
  reassembly_timeout_pos := ok_.reassembly_timeout_pos
  mtu_ge := by
    show (if withTaken6 e6 taken = [] then 576 else 1280) ≤ (1280#usize : Usize).val
    split <;> decide
  mtu_le := by show (1280#usize : Usize).val ≤ 65535; decide
  addrs4_ok := ok_.addrs4_ok
  addrs6_ok := addrs6_withTaken6 ok_.addrs6_ok unicast
  groups4_ok := ok_.groups4_ok
  groups6_ok := ok_.groups6_1280

theorem walkFrom_hostOf (x4 y4 : List Cidr4) (x6 y6 : List Cidr6) (c' : Config) :
    walkFrom (hostOf c' x4 x6 g4 g6) = walkFrom (hostOf c y4 y6 g4 g6) :=
  walkFrom_same rfl rfl

theorem configOk_hostTaking6 (ok_ : NativeConfigOk c e4 e6 g4 g6) (p : Bytes) :
    ConfigOk { c with mtu := 1280#usize, any_ip := false } e4
      (withTaken6 e6 (takenFor6 s.host p)) g4 g6 :=
  configOk_withTaken6 ok_ fun d named =>
    takes6_unicast (by obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named; exact takes)

/-- What the wider host accepts of the packet, the host that holds the address accepts. -/
theorem accepted6_held (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Bytes}
    {protocol pos : Nat} :
    Accepted6 (hostTaking6 c e4 e6 g4 g6 s.host p) p protocol pos ↔
      Accepted6 (hostOf { c with mtu := 1280#usize, any_ip := false } e4
        (withTaken6 e6 (takenFor6 s.host p)) g4 g6) p protocol pos := by
  have own := own6_withTaken6 (c := { c with mtu := 1280#usize, any_ip := false }) (e4 := e4)
    (e6 := e6) (g4 := g4) (g6 := g6) (takenFor6 s.host p)
  have config := configOk_hostTaking6 (s := s) inv.cfgOk p
  have read : walkFrom (hostTaking6 c e4 e6 g4 g6 s.host p) = walkFrom (hostOf
      { c with mtu := 1280#usize, any_ip := false } e4 (withTaken6 e6 (takenFor6 s.host p)) g4 g6) :=
    walkFrom_same rfl rfl
  unfold Accepted6
  rw [read, addressed6_hostTaking6 inv, addressed6_iff _ _ _ _ _ config, own]
  refine and_congr_right fun wf => and_congr_left fun _ => and_congr_right fun _ => ?_
  rw [Bool.and_eq_true, Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  rw [Bool.or_eq_true, Bool.or_eq_true]
  refine ⟨fun wider => wider.imp id fun joined => groups6_withTaken6 (c := c) joined, ?_⟩
  rintro (named | joined)
  · exact .inl named
  · simp only [hostOf, RfcFormIpReading.ipHostOf, withTaken6, List.map_append, List.any_append,
      Bool.or_eq_true] at joined
    rcases joined with (all | solicited | added) | reported
    · exact .inr (Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 all)))))
    · exact .inr (Bool.or_eq_true_iff.2 (.inl (Bool.or_eq_true_iff.2 (.inr solicited))))
    · exfalso
      cases which : (takenFor6 s.host p).v6 with
      | none => simp [which] at added
      | some d =>
        obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 which
        have single := takes6_unicast takes
        unfold unicastSource6 at single
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at single
        simp only [which, Option.toList_some, List.map_cons, List.map_nil, List.any_cons,
          List.any_nil, Bool.or_false, beq_iff_eq] at added
        have group : multicast6 (destination6 p) = true := by rw [added]; rfl
        have to_ : (packetTo6 p).val = v6Dst p := by
          show (BitVec.ofNat 128 (v6Dst p)).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
            have := beNat_lt p 24 16; unfold v6Dst; norm_num at *; omega)]
        rw [destination6_eq p wf.1, ← to_, multicast6_natBytes _ (u128_lt _)] at group
        exact single.2 (of_decide_eq_true group)
    · exact .inr (Bool.or_eq_true_iff.2 (.inr reported))

/-- What the stack takes in for a packet is a unicast address, by a router it holds. -/
theorem takenFor6_fits (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (p : Bytes) :
    (takenFor6 s.host p).Fits6 e6 where
  unicast := fun d named =>
    takes6_unicast (by obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named; exact takes)
  router := by
    intro some_ none
    obtain ⟨d, named⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named
    obtain ⟨addrs, readAddrs, _, taken⟩ := inv.addr6
    have whole : addrs = s.host.v6.to_slice := (Library.ok_inj readAddrs).symm
    subst whole
    have nothing : (ipAdmissionView s.host).addresses6 = [] := by
      rw [← none]; simpa [ipAdmissionView] using taken
    unfold IpAdmissionView.takes6 at takes
    simp only [Bool.and_eq_true] at takes
    obtain ⟨_, router⟩ := takes
    obtain ⟨gateway, _, held⟩ := (Option.any_eq_true _ _).mp router
    simp [IpAdmissionView.holds6, nothing] at held

#print axioms takenFor6_fits
#print axioms accepted6_held

end StackGlue.Poll
