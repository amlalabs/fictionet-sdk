import DhcpEngine.Top.Server.Check
import DhcpEngine.Effect.Server.Top.New
import DhcpEngine.Top.Server.Should.Rfc

/-! # The refutation for the server's SHOULDs

The memory, configuration and restored binding of `DhcpEngineServerCheck`,
with an offers arena of one row in the state a caller sets up an arena in,
`Offer::EMPTY`: held until 0 ms, a hold long over. `Server::new` holds no
offer (`offers_len` 0, `new_ok1`).

The mutant `keepTick` is a `tick` that keeps the arena's offer row, whose
hold has ended, as held. `refutes_keep`: the RFC statement fails for it,
since after the tick the address of that row is on record as offered
although no offer held for it was held past the clock
(`Dhcp.OfferReclaimShould`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerCheck

namespace DhcpServerShouldCheck

variable {M B O D Pl J : Type}

/-- `Offer::EMPTY`: a row not yet written, held until 0 ms. -/
def offerEmpty : server.Offer where
  pool := 0#usize
  key := DhcpBuild.key
  hardware := server.Hardware.EMPTY
  address := DhcpAddress.unspecified
  xid := 0#u32
  lease := .Infinity
  params := server.Params.EMPTY
  held_until_ms := 0#u64

def offers1 : Slice server.Offer := Slice.from [offerEmpty] (by scalar_tac)

def arenas1 : server.Arenas Unit (Slice server.Binding) (Slice server.Offer) (Slice server.Declined)
    (Slice server.places.Place) (Slice U8) :=
  { arenas0 with offers := offers1 }

def s1_pre : server.Server Unit (Slice server.Binding) (Slice server.Offer) (Slice server.Declined)
    (Slice server.places.Place) (Slice U8) :=
  { s0_pre with arenas := arenas1 }

theorem built_places1_exists :
    ∃ p', server.upkeep.Server.build_places mem s1_pre =
      ok { s1_pre with arenas := { s1_pre.arenas with places := p' } } := by
  have hsum : DhcpServerView.poolSum cfg.pools.val = 101 := by
    simp [DhcpServerView.poolSum, cfg, pools0_val, pool0]
  obtain ⟨p', _, hok, -⟩ := DhcpServerUpkeep.build_places_spec
    (P := DhcpServerInv.inPlaces (DhcpServerView.poolSum cfg.pools.val) 101 1)
    mem (lawful _) s1_pre rows0 decl0 places0 rfl (by simp [s1_pre, s0_pre, rows0])
    rfl (by simp [s1_pre, s0_pre]) rfl (by simp [s1_pre, s0_pre, hsum])
    (by
      have hpl : places0.val.length = 103 := by unfold places0; rw [Slice.from_val, List.length_replicate]
      simp [s1_pre, s0_pre, cfg, pools0_val, hpl])
    (fun _ => Iff.rfl)
  exact ⟨p', hok⟩

/-- The server `Server::new` makes from `arenas1` at one second. -/
noncomputable def s1 : server.Server Unit (Slice server.Binding) (Slice server.Offer)
    (Slice server.Declined) (Slice server.places.Place) (Slice U8) :=
  { s1_pre with arenas := { arenas1 with places := built_places1_exists.choose } }

/-- `Server::new` accepts `arenas1` as it accepts `arenas0`: it reads no
offer row. -/
theorem new_ok1 : server.Server.new mem cfg arenas1 1000#u64 restored0 = ok (some s1) := by
  exact (DhcpEffect.Server.new_effect mem cfg arenas1 1000#u64 restored0 (some s1)).mpr
    (DhcpEffect.Server.NewRun.made (sj := joined0) (sd := decl0) (spl := places0) (inside := 101#u64)
      (left := 0#u64) (lists := 2#u64) (need := 103#u64) (secs := 1#u64) (sb := rows0)
      (outside := 0#usize) (built := s1)
      (by scalar_tac) sound_ok rfl (by rw [joined0_len, joined_bytes]; scalar_tac) rfl
      pool_addresses_ok (by rw [decl0_len, rows_cast]; scalar_tac)
      (by rw [decl0_len, rows_cast]; exact u64_sub 101#u64 101#u64 0#u64 (by decide) (by decide))
      (by show 2#u64 * UScalar.cast .U64 (Slice.len pools0) = ok 2#u64
          rw [pools0_len, pools_cast]; exact u64_mul 2#u64 1#u64 2#u64 (by decide))
      rfl (u64_add 101#u64 2#u64 103#u64 (by decide))
      (by rw [places0_len, places_cast]; scalar_tac)
      (u64_div 1000#u64 1000#u64 1#u64 (by decide) rfl) rfl bindings_ok declined_ok outside_ok
      (by rw [outside_cast]; scalar_tac)
      (by rw [outside_cast, heads_cast]; exact built_places1_exists.choose_spec))

/-- The mutant: a `tick` that keeps the arena's offer row as held. -/
def keepTick (_inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (_ms : U64) : Result (Bool × server.Server M B O D Pl J) :=
  ok (true, { s with offers_len := 1#usize })

/-- RFC 2131 section 3.1 step 2: a server whose tick keeps an offer whose
hold has ended breaks the statement on the one-tick run from `s1`. -/
theorem refutes_keep : ¬ (srvShouldsRfc @keepTick) := by
  intro h
  have hrun := h mem (lawful _) (lawful _) (lawful _) (lawful _) (lawful _) cfg arenas1 1000#u64 restored0 s1 new_ok1 1
    (fun i => if i = 0 then s1 else { s1 with offers_len := 1#usize }) (fun _ => true)
    (fun _ => 0#u64) (fun _ => true) (fun _ => Slice.new U8) (fun _ => DhcpAddress.unspecified)
    (fun _ => Slice.new U8) (fun _ => .Silent) (fun _ => Slice.new U8) rfl
    (by intro i hi; obtain rfl : i = 0 := (by omega); rfl) 0 (by omega)
  have hkeep := hrun.1 rfl rfl (srvAddr offerEmpty.address)
    (by simp [mem, s1, s1_pre, s0_pre, arenas1, arenas0])
  simp [mem, s1, s1_pre, s0_pre, arenas1, offers1, Slice.from_val] at hkeep

/-! ## The witness -/

/-- The witness of `server_meets_rfc_rfc` (`DhcpServerCheck.witness`), the
one-call run of a real `tick`, with its first call. -/
theorem witness :
    ∃ (M B O D Pl J : Type) (inst : server.Memory M B O D Pl J)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_BindingsSliceBindingInst
        inst.coreconvertAsMutSelf_BindingsSliceBindingInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OffersSliceOfferInst
        inst.coreconvertAsMutSelf_OffersSliceOfferInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
        inst.coreconvertAsMutSelf_DeclinedSliceDeclinedInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_PlacesSlicePlaceInst
        inst.coreconvertAsMutSelf_PlacesSlicePlaceInst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        inst.coreconvertAsMutSelf_JoinedSliceU8Inst)
      (config : server.config.Config) (arenas : server.Arenas M B O D Pl J) (now : U64)
      (restored : server.Restored) (s0 : server.Server M B O D Pl J)
      (_ : server.Server.new inst config arenas now restored = ok (some s0))
      (n : Nat) (st : Nat → server.Server M B O D Pl J) (ticks : Nat → Bool) (ms : Nat → U64)
      (done : Nat → Bool) (payload : Nat → Slice U8) (iface : Nat → core.net.ip_addr.Ipv4Addr)
      (out : Nat → Slice U8) (outcome : Nat → server.Outcome) (out' : Nat → Slice U8)
      (_ : st 0 = s0)
      (_ : ∀ i < n, if ticks i then server.Server.tick inst (st i) (ms i) = ok (done i, st (i + 1))
          else server.Server.receive inst (st i) (payload i) (iface i) (out i) =
            ok (outcome i, st (i + 1), out' i))
      (i : Nat) (_ : i < n), True :=
  ⟨Unit, Slice server.Binding, Slice server.Offer, Slice server.Declined,
    Slice server.places.Place, Slice U8, mem, lawful _, lawful _, lawful _, lawful _, lawful _,
    cfg, arenas0, 1000#u64, restored0, s0, new_ok, 1, fun _ => s0, fun _ => true,
    fun _ => 18446744073709551615#u64, fun _ => false, fun _ => Slice.new U8,
      fun _ => DhcpAddress.unspecified,
    fun _ => Slice.new U8, fun _ => .Silent, fun _ => Slice.new U8, rfl,
    (fun i hi => by obtain rfl : i = 0 := (by omega); exact tick_ok), 0, by omega, trivial⟩

end DhcpServerShouldCheck
