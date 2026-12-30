import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Lemmas.Server.Budget
import DhcpEngine.Lemmas.Server.Count
import DhcpEngine.Record.Build
import DhcpEngine.Effect.Server.Top.New
import DhcpEngine.Effect.Server.Config.BootSound
import DhcpEngine.Effect.Server.Config.ClassesSound
import DhcpEngine.Effect.Server.Config.ClassesVendor
import DhcpEngine.Effect.Server.Config.ClientsSound
import DhcpEngine.Effect.Server.Config.ClientsVendor
import DhcpEngine.Effect.Server.Config.ExplicitSound
import DhcpEngine.Effect.Server.Config.ExplicitVendor
import DhcpEngine.Effect.Server.Config.Leased
import DhcpEngine.Effect.Server.Config.LeaseSound
import DhcpEngine.Effect.Server.Config.OnPool
import DhcpEngine.Effect.Server.Config.PoolSound
import DhcpEngine.Effect.Server.Config.PoolsSound
import DhcpEngine.Effect.Server.Config.SettingsSound
import DhcpEngine.Effect.Server.Config.Sound
import DhcpEngine.Effect.Server.Config.SubnetsSound
import DhcpEngine.Effect.Server.Config.SubnetsVendor
import DhcpEngine.Effect.Server.Config.TimerSound
import DhcpEngine.Effect.Server.Config.Contiguous
import DhcpEngine.Effect.Server.Config.VendorSound
import DhcpEngine.Effect.Server.Budget.ReplyBytesMax
import DhcpEngine.Effect.Server.Top.KeyBytesMax
import DhcpEngine.Effect.Server.Request.JoinedBytes
import DhcpEngine.Effect.Server.Budget.ControlBytes
import DhcpEngine.Effect.Server.Budget.ExplicitLongest
import DhcpEngine.Effect.Server.Budget.ClientsLongest
import DhcpEngine.Effect.Server.Budget.ClassesLongest
import DhcpEngine.Effect.Server.Budget.SubnetsLongest
import DhcpEngine.Effect.Server.Budget.DefaultLongest
import DhcpEngine.Effect.Server.Budget.CodeCost
import DhcpEngine.Effect.Server.Budget.SizesFit
import DhcpEngine.Effect.Server.Budget.CountAll
import DhcpEngine.Effect.Server.Budget.ConfiguredBroadcastsLegal
import DhcpEngine.Effect.Server.Budget.DefaultBroadcastLegal
import DhcpEngine.Effect.Server.Budget.BroadcastsLegal
import DhcpEngine.Effect.Server.Budget.Fits
import DhcpEngine.Effect.Server.Top.Tick
import DhcpEngine.Effect.Server.Table.BindingsSound
import DhcpEngine.Effect.Server.Table.BindingSound
import DhcpEngine.Effect.Server.Table.StoredSound
import DhcpEngine.Effect.Server.Table.ParamsSound
import DhcpEngine.Effect.Server.Table.ParamsVendor
import DhcpEngine.Effect.Server.Table.FirstOfClient
import DhcpEngine.Effect.Server.Table.SoleHolder
import DhcpEngine.Effect.Server.Table.DeclinedSound
import DhcpEngine.Effect.Values.DurLe

/-! # Concrete witnesses for the server's acceptance test

A server `Server::new` accepts, for `EngineDhcpAcceptance.lean`: memory of plain slices
(`mem`, lawful), one pool on 192.168.0.0/24 leasing .100 to .200 with the
server at .1, no parameter tables (`cfg`), and one restored binding: the
client with hardware address 02:02:02:02:02:02 holds 192.168.0.100 on an
infinite lease (`row0`). `new_ok` evaluates `Server::new` on them, and
`tick_ok` one `tick` of the server it makes: a tick past `LIMIT`, which
reports no change. `witness` is that one-call run.

The mutant `mutTick` is a `tick` that forgets every binding.
`refutes_forget`: the RFC statement fails for it, since RFC 2131 keeps an
active binding across a tick (`Dhcp.ServerTickStep`) and the one tick of a
run from `s0` drops the client's live lease. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineRfc DhcpServerEffect

namespace DhcpServerCheck

variable {M B O D Pl J : Type}

/-! ## Arithmetic and slices on literals -/

theorem okOf {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem usize_add (a b c : Usize) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := okOf (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_add (a b c : U64) (h : a.val + b.val = c.val) : a + b = ok c := by
  obtain ⟨z, hz, hzv⟩ := okOf (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_sub (a b c : U64) (h : b.val ≤ a.val) (hc : a.val - b.val = c.val) : a - b = ok c := by
  obtain ⟨z, hz, hzv⟩ := okOf (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_mul (a b c : U64) (h : a.val * b.val = c.val) : a * b = ok c := by
  obtain ⟨z, hz, hzv⟩ := okOf (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem u64_div (a b c : U64) (hb : b.val ≠ 0) (h : a.val / b.val = c.val) : a / b = ok c := by
  obtain ⟨z, hz, hzv⟩ := UScalar.div_spec a hb
  have : z = c := UScalar.eq_of_val_eq (by omega)
  rwa [this] at hz

theorem len_nil {α : Type} (s : Slice α) (h : s.val = []) : Slice.len s = 0#usize :=
  UScalar.eq_of_val_eq (by simp [h])

theorem len_new {α : Type} : Slice.len (Slice.new α) = 0#usize := len_nil _ (Slice.new_val α)

theorem len_one {α : Type} (x : α) (h : [x].length ≤ Usize.max) :
    Slice.len (Slice.from [x] h) = 1#usize :=
  UScalar.eq_of_val_eq (by simp)

theorem index_one {α : Type} (x : α) (h : [x].length ≤ Usize.max) :
    Slice.index_usize (Slice.from [x] h) 0#usize = ok x := by
  rw [DhcpServerSound.index_ok _ _ (by simp)]
  simp

/-- The words of `Codes::NONE`. -/
theorem zero_word (k : Nat) : ([0#u64, 0#u64, 0#u64, 0#u64][k]?).getD 0#u64 = 0#u64 := by
  rcases k with _ | _ | _ | _ | k <;> simp

theorem codes_none (code : U8) : Codes.has (Array.repeat 4#usize 0#u64) code = ok false := by
  rw [DhcpServerHostReq.codes_has_spec]
  simp [DhcpServerView.codesHas, zero_word]

/-! ## The memory -/

/-- Each arena a slice, read and written in place. -/
def mem : server.Memory Unit (Slice server.Binding) (Slice server.Offer) (Slice server.Declined)
    (Slice server.places.Place) (Slice U8) where
  coreconvertAsRefSelf_BindingsSliceBindingInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_BindingsSliceBindingInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_OffersSliceOfferInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_OffersSliceOfferInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_DeclinedSliceDeclinedInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_DeclinedSliceDeclinedInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_PlacesSlicePlaceInst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_PlacesSlicePlaceInst := ⟨fun s => ok (s, fun s' => s')⟩
  coreconvertAsRefSelf_JoinedSliceU8Inst := ⟨fun s => ok s⟩
  coreconvertAsMutSelf_JoinedSliceU8Inst := ⟨fun s => ok (s, fun s' => s')⟩

theorem lawful (T : Type) :
    Machines.Storage.SliceLawful (⟨fun s => ok s⟩ : core.convert.AsRef (Slice T) (Slice T))
      ⟨fun s => ok (s, fun s' => s')⟩ :=
  fun x => ⟨x, fun s' => s', rfl, ⟨rfl, fun _ _ => rfl⟩⟩

/-! ## The configuration -/

/-- 192.168.0.0/24, the server at .1, leasing .100 to .200. -/
def pool0 : server.config.Pool where
  network := 3232235520#u32
  mask := 4294967040#u32
  server_address := 3232235521#u32
  first := 3232235620#u32
  last := 3232235720#u32
  authority := .Extends
  renewal_time := none
  rebinding_time := none

def pools0 : Slice server.config.Pool := Slice.from [pool0] (by scalar_tac)

/-- One pool, no parameter tables, no Host Requirements parameters, an hour's
default lease and a day's longest, and option 43 values of several items
(RFC 2132 §8.4). -/
def cfg : server.config.Config where
  pools := pools0
  values := Slice.new U8
  explicit := Slice.new server.config.Param
  clients := Slice.new server.config.ClientParam
  classes := Slice.new server.config.ClassParam
  subnets := Slice.new server.config.SubnetParam
  recognized := Array.repeat 4#usize 0#u64
  host := DhcpBuild.hostContext (ethernet := true)
  default_lease := .Seconds 3600#u32
  maximum_lease := .Seconds 86400#u32
  lease_requests := .Honored
  offer_hold_ms := 60000#u64
  decline_probation_s := none
  unicast := .Possible
  boot_server := 0#u32
  server_name := Slice.new U8
  boot_file := Slice.new U8
  client_id_bytes_max := 64#usize
  hardware_clients_max := 1#usize
  vendor_items := .Several

-- `cfg` as the loops rebuild it from its fields.
set_option quotPrecheck false in
local notation "cfgR" =>
  ({ pools := cfg.pools, values := cfg.values, explicit := cfg.explicit, clients := cfg.clients,
     classes := cfg.classes, subnets := cfg.subnets, recognized := cfg.recognized,
     host := cfg.host, default_lease := cfg.default_lease, maximum_lease := cfg.maximum_lease,
     lease_requests := cfg.lease_requests, offer_hold_ms := cfg.offer_hold_ms,
     decline_probation_s := cfg.decline_probation_s, unicast := cfg.unicast,
     boot_server := cfg.boot_server, server_name := cfg.server_name, boot_file := cfg.boot_file,
     client_id_bytes_max := cfg.client_id_bytes_max,
     hardware_clients_max := cfg.hardware_clients_max, vendor_items := cfg.vendor_items } :
    server.config.Config)

/-! ## `config::sound` on `cfg` -/

theorem pools0_len : Slice.len pools0 = 1#usize := len_one _ _

theorem pools0_val : pools0.val = [pool0] := Slice.from_val _ _

theorem pool_sound_ok : server.config.pool_sound pool0 = ok true := by
  rw [pool_sound_true]
  exact {
    contiguous := by simp +decide [contiguous_eq, pool0]
    network := by decide
    host := by simp +decide [DhcpEngineValues.host_address_spec, Dhcp.hostAddress, pool0]
    order := by decide
    firstOn := by simp +decide [on_pool_eq, pool0]
    lastOn := by simp +decide [on_pool_eq, pool0]
    firstUsable := by simp +decide [DhcpEngineValues.usable_spec, pool0]
    lastUsable := by simp +decide [DhcpEngineValues.usable_spec, pool0]
    renewal := by simp [timer_sound_eq, timerOk, pool0]
    rebinding := by simp [timer_sound_eq, timerOk, pool0] }

theorem leased_ok : server.config.leased pools0 pool0.server_address = ok false := by
  rw [leased_eq, pools0_val]
  simp +decide [leasedIn, pool0]

theorem pools_ok : server.config.pools_sound cfg.pools = ok true := by
  rw [pools_sound_true]
  intro j hj
  have hv : cfg.pools.val = [pool0] := pools0_val
  have hj0 : j = 0 := by simp [hv] at hj; omega
  subst hj0
  have h0 : cfg.pools.val[0] = pool0 := by simp [hv]
  exact {
    sound := by rw [h0]; exact pool_sound_ok
    alone := fun u hu => by
      have hd : cfg.pools.val.drop (u.val + 1) = [] := List.drop_eq_nil_of_le (by rw [hv]; simp)
      rw [overlaps_later_eq _ _ (by rw [hu]; exact hj)]
      simp only [hd, List.any_nil]
    free := by rw [h0]; exact leased_ok }

theorem settings_ok : server.config.settings_sound cfg = ok true := by
  rw [settings_sound_true]
  exact {
    defaultLease := by simp +decide [lease_sound_eq, leaseOk, cfg]
    maximumLease := by simp +decide [lease_sound_eq, leaseOk, cfg]
    leaseOrder := by simp +decide [DhcpEffect.dur_le_eq, DhcpEffect.durLe, cfg]
    offerHold := by simp [cfg]
    clientIdMax := by simp [cfg]
    keepalive := by simp [cfg, DhcpBuild.hostContext]
    probation := fun p hp => by simp [cfg] at hp }

theorem boot_ok : server.config.boot_sound cfg = ok true := by
  rw [boot_sound_true]
  exact {
    nameShort := by simp [cfg]
    fileShort := by simp [cfg]
    nameText := by simp [no_nul_eq, cfg]
    fileText := by simp [no_nul_eq, cfg] }

theorem tables_ok :
    server.config.explicit_sound cfg = ok true ∧ server.config.clients_sound cfg = ok true ∧
      server.config.classes_sound cfg = ok true ∧ server.config.subnets_sound cfg = ok true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [explicit_sound_true]
    intro j hj
    simp [cfg] at hj
  · rw [clients_sound_true]
    intro j hj
    simp [cfg] at hj
  · rw [classes_sound_true]
    intro j hj
    simp [cfg] at hj
  · rw [subnets_sound_true]
    intro j hj
    simp [cfg] at hj

/-! ## `budget::fits` on `cfg` -/

/-- With no tables and no Host Requirements parameters, only the pool's subnet
mask (option 1) costs octets. -/
theorem cost_bare (c : server.config.Config) (he : c.explicit.val = [])
    (hcl : c.clients.val = []) (hcs : c.classes.val = []) (hsn : c.subnets.val = [])
    (hr : c.recognized = Array.repeat 4#usize 0#u64) (code : U8) :
    server.budget.code_cost c code = ok (if code = 1#u8 then 6#usize else 0#usize) := by
  obtain ⟨e, he', hev⟩ := DhcpServerBudget.explicit_longest_eq c code (by simp [he])
  obtain ⟨cl, hcl', hclv⟩ := DhcpServerBudget.clients_longest_eq c code (by simp [hcl])
  obtain ⟨cs, hcs', hcsv⟩ := DhcpServerBudget.classes_longest_eq c code (by simp [hcs])
  obtain ⟨sn, hsn', hsnv⟩ := DhcpServerBudget.subnets_longest_eq c code (by simp [hsn])
  have hd : server.budget.default_longest c code = ok 0#usize :=
    (DhcpServerBudget.default_longest_effect c code _).2 (.unrecognized (by rw [hr, codes_none]))
  rw [he, DhcpServerBudget.longestOf] at hev
  rw [hcl, DhcpServerBudget.longestOf] at hclv
  rw [hcs, DhcpServerBudget.longestOf] at hcsv
  rw [hsn, DhcpServerBudget.longestOf] at hsnv
  simp only [List.foldl_nil] at hev hclv hcsv hsnv
  obtain ⟨x, hx, hxv⟩ := DhcpServerBudget.code_cost_eq c code e cl cs sn 0#usize he' hcl' hcs' hsn'
    hd (by omega) (by omega) (by omega) (by rw [hsnv]; split <;> omega) (by simp)
  rw [hx]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hxv, hev, hclv, hcsv, hsnv]
  by_cases h1 : code = 1#u8 <;> simp [DhcpServerBudget.costFrom, h1]

theorem cost_cfg (code : U8) :
    server.budget.code_cost cfg code = ok (if code = 1#u8 then 6#usize else 0#usize) :=
  cost_bare _ (by simp [cfg]) (by simp [cfg]) (by simp [cfg]) (by simp [cfg]) rfl code

theorem sizes_ok : server.budget.sizes_fit cfg = ok true := by
  rw [DhcpServerBudget.sizes_fit_eq cfg (fun n => if n = 1 then 6 else 0)
    (fun code => ⟨_, cost_cfg code, by
      by_cases h1 : code = 1#u8
      · simp [h1]
      · have : code.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
        simp [h1, this]⟩)
    (fun _ _ => by split <;> omega) (by simp [cfg])]
  rw [show DhcpServerBudget.sumFrom (fun n => if n = 1 then 6 else 0) 1 = 6 from by
    decide +kernel]
  simp [cfg]

theorem broadcasts_ok : server.budget.broadcasts_legal cfg = ok true := by
  refine (DhcpServerBudget.broadcasts_legal_true cfg).2 fun pool _ => ⟨?_, ?_⟩
  · have h0 : DhcpServerBudget.countOf cfg pool 28#u8 = 0 := by
      simp [DhcpServerBudget.countOf, cfg]
    obtain ⟨n, hn, hnv⟩ := DhcpServerBudget.count_all_eq cfg pool 28#u8 (by rw [h0]; scalar_tac)
    exact (DhcpServerBudget.configured_broadcasts_legal_true cfg pool).2
      ⟨n, hn, fun u hu => by rw [hnv, h0] at hu; omega⟩
  · exact (DhcpServerBudget.default_broadcast_legal_true cfg pool).2
      ⟨false, by simp only [cfg, codes_none], fun h => by simp at h⟩

theorem fits_ok : server.budget.fits cfg = ok true :=
  (DhcpServerBudget.fits_true cfg).2 ⟨sizes_ok, broadcasts_ok⟩

theorem vendor_ok : server.config.vendor_sound cfg = ok true := by
  rw [vendor_sound_true]
  refine { explicit := ?_, clients := ?_, classes := ?_, subnets := ?_ }
  · rw [explicit_vendor_true]
    intro j hj
    simp [cfg] at hj
  · rw [clients_vendor_true]
    intro j hj
    simp [cfg] at hj
  · rw [classes_vendor_true]
    intro j hj
    simp [cfg] at hj
  · rw [subnets_vendor_true]
    intro j hj
    simp [cfg] at hj

theorem sound_ok : server.config.sound cfg = ok true := by
  obtain ⟨h1, h2, h3, h4⟩ := tables_ok
  rw [sound_true]
  exact { pools := pools_ok, settings := settings_ok, boot := boot_ok, explicit := h1,
          clients := h2, classes := h3, subnets := h4, vendor := vendor_ok, fits := fits_ok }

/-! ## The restored binding and the server -/

/-- The hardware key 02:02:02:02:02:02 (Ethernet). -/
def key0 : server.Key where
  kind := .Hardware
  htype := 1#u8
  length := 6#usize
  octets := Array.repeat 255#usize 2#u8

def params0 : server.Params where
  count := 0#usize
  entries := Array.repeat 154#usize DhcpBuild.stored
  octets := Array.repeat 308#usize 0#u8

/-- The client's binding: 192.168.0.100 on pool 0, an infinite lease, live. -/
def row0 : server.Binding where
  pool := 0#usize
  key := key0
  hardware := server.Hardware.EMPTY
  address := DhcpAddress.addr 3232235620#u32
  expires_s := none
  state := .Live
  params := params0

def rows0 : Slice server.Binding := Slice.from [row0] (by scalar_tac)

/-- A joined-value arena of `JOINED_BYTES` octets. -/
@[irreducible] def joined0 : Slice U8 :=
  Slice.from (List.replicate 196521 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- A declined row for each of the pool's 101 addresses. -/
@[irreducible] def decl0 : Slice server.Declined :=
  Slice.from (List.replicate 101 DhcpBuild.declined)
    (by rw [List.length_replicate]; scalar_tac)

/-- A place row for each of the pool's 101 addresses plus two list heads. -/
@[irreducible] def places0 : Slice server.places.Place :=
  Slice.from (List.replicate 103 server.places.Place.EMPTY)
    (by rw [List.length_replicate]; scalar_tac)

def arenas0 : server.Arenas Unit (Slice server.Binding) (Slice server.Offer) (Slice server.Declined)
    (Slice server.places.Place) (Slice U8) where
  bindings := rows0
  offers := Slice.new server.Offer
  declined := decl0
  places := places0
  joined := joined0

def restored0 : server.Restored := DhcpBuild.restored (bindings := 1#usize)

/-- The server before `build_places` populates its free lists. -/
def s0_pre : server.Server Unit (Slice server.Binding) (Slice server.Offer) (Slice server.Declined)
    (Slice server.places.Place) (Slice U8) where
  now_ms := 1000#u64
  bindings_len := 1#usize
  offers_len := 0#usize
  declined_len := 0#usize
  declined_outside_max := 0#usize
  heads := 101#usize
  config := cfg
  arenas := arenas0

theorem places0_len : Slice.len places0 = 103#usize :=
  UScalar.eq_of_val_eq (by unfold places0; rw [Slice.len_val, Slice.length, Slice.from_val, List.length_replicate]; rfl)

theorem built_places_exists :
    ∃ p', server.upkeep.Server.build_places mem s0_pre =
      ok { s0_pre with arenas := { s0_pre.arenas with places := p' } } := by
  have hsum : DhcpServerView.poolSum cfg.pools.val = 101 := by
    simp [DhcpServerView.poolSum, cfg, pools0_val, pool0]
  obtain ⟨p', _, hok, -⟩ := DhcpServerUpkeep.build_places_spec
    (P := DhcpServerInv.inPlaces (DhcpServerView.poolSum cfg.pools.val) 101 1)
    mem (lawful _) s0_pre rows0 decl0 places0 rfl (by simp [s0_pre, rows0])
    rfl (by simp [s0_pre]) rfl (by simp [s0_pre, hsum])
    (by
      have hpl : places0.val.length = 103 := by unfold places0; rw [Slice.from_val, List.length_replicate]
      simp [s0_pre, cfg, pools0_val, hpl])
    (fun _ => Iff.rfl)
  exact ⟨p', hok⟩

/-- The built places arena `Server::new` leaves in `s0`. -/
noncomputable def places0_built : Slice server.places.Place := built_places_exists.choose

/-- The server `Server::new` makes at one second. -/
noncomputable def s0 : server.Server Unit (Slice server.Binding) (Slice server.Offer)
    (Slice server.Declined) (Slice server.places.Place) (Slice U8) :=
  { s0_pre with arenas := { arenas0 with places := places0_built } }

theorem rows0_val : rows0.val = [row0] := Slice.from_val _ _

theorem rows0_len : Slice.len rows0 = 1#usize := len_one _ _

theorem rows0_idx : Slice.index_usize rows0 0#usize = ok row0 := index_one _ _

theorem params_ok : server.table.params_sound params0 = ok true :=
  (DhcpServerEffect.params_sound_true params0).2
    ⟨by simp [params0], fun k hk => by simp [params0] at hk⟩

theorem stored_ok : server.table.stored_sound .Several params0 = ok true :=
  (DhcpServerEffect.stored_sound_true .Several params0).2
    ⟨params_ok, (DhcpServerEffect.params_vendor_true .Several params0).2
      ⟨by simp [params0], fun k hk => by simp [params0] at hk⟩⟩

theorem binding_ok : server.table.binding_sound cfgR row0 1#u64 = ok true :=
  (DhcpServerEffect.binding_sound_true cfgR row0 1#u64).2
    { pool := by simp [cfg, pools0_val, row0]
      key := by simp [row0, key0]
      hw_len := by simp [row0, server.Hardware.EMPTY]
      hardware := fun _ => by simp [row0, key0]
      on_pool := by
        rw [on_pool_eq]
        simp +decide [row0]
      expiry := fun t ht => by simp [row0] at ht
      stored := stored_ok }

theorem sole_ok : server.table.sole_holder rows0 0#usize 1#u64 = ok true :=
  (DhcpServerEffect.sole_holder_true rows0 0#usize 1#u64 (by simp [rows0_val])).2
    (fun _ j hj => by simp at hj)

theorem bindings_ok : server.table.bindings_sound cfg rows0 1#usize 1#u64 = ok true := by
  refine (DhcpServerEffect.bindings_sound_true cfg rows0 1#usize 1#u64).2
    ⟨by simp [rows0_val], fun k hk => ?_⟩
  have hk0 : k = 0#usize := UScalar.eq_of_val_eq (by simp at hk ⊢; omega)
  subst hk0
  have hidx : rows0.val[(0#usize).val]'(by simp [rows0_val]) = row0 := by simp [rows0_val]
  refine ⟨?_, ?_, sole_ok⟩
  · rw [hidx]
    exact binding_ok
  · rw [DhcpServerEffect.first_of_client_true rows0 0#usize (by simp [rows0_val]),
      DhcpServerEffect.binding_for_effect rows0 0#usize _ _ (by simp)]
    exact .none fun j hj => by simp at hj

theorem joined0_len : Slice.len joined0 = 196521#usize :=
  UScalar.eq_of_val_eq (by unfold joined0; rw [Slice.len_val, Slice.length, Slice.from_val, List.length_replicate]; rfl)

theorem decl0_len : Slice.len decl0 = 101#usize :=
  UScalar.eq_of_val_eq (by unfold decl0; rw [Slice.len_val, Slice.length, Slice.from_val, List.length_replicate]; rfl)

theorem joined_bytes : server.request.JOINED_BYTES = 196521#usize :=
  JOINED_BYTES_eq

theorem rows_cast : UScalar.cast .U64 (101#usize : Usize) = 101#u64 :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)

theorem pools_cast : UScalar.cast .U64 (1#usize : Usize) = 1#u64 :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)

theorem places_cast : UScalar.cast .U64 (103#usize : Usize) = 103#u64 :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)

theorem heads_cast : UScalar.cast .Usize (101#u64 : U64) = 101#usize :=
  UScalar.eq_of_val_eq (by
    rw [UScalar.cast_val_eq]
    have hb := System.Platform.numBits_eq
    rcases hb with h | h <;> simp [h])

theorem outside_cast : UScalar.cast .Usize (0#u64 : U64) = 0#usize :=
  UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; simp)

/-- The pool leases 101 addresses, .100 to .200. -/
theorem pool_addresses_ok : server.config.pool_addresses pools0 = ok 101#u64 := by
  obtain ⟨r, hr, hrv⟩ := DhcpServerEffect.pool_addresses_spec pools0
  rw [hr]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hrv]
  simp [DhcpServerView.poolCount, pools0, pool0]

theorem outside_ok : server.table.outside_rows decl0 0#usize pools0 = ok 0#usize := by
  obtain ⟨r, hr, hrv⟩ := DhcpServerCount.outside_rows_spec decl0 0#usize pools0 (by simp)
  rw [hr]
  congr 1
  apply UScalar.eq_of_val_eq
  simpa using hrv

theorem declined_ok : server.table.declined_sound decl0 0#usize 1#u64 = ok true :=
  (DhcpServerEffect.declined_sound_true decl0 0#usize 1#u64).2 ⟨by simp, fun k hk => by simp at hk⟩

/-- `Server::new` accepts the configuration, the arenas and the restored
binding at one second. -/
theorem new_ok : server.Server.new mem cfg arenas0 1000#u64 restored0 = ok (some s0) := by
  exact (DhcpEffect.Server.new_effect mem cfg arenas0 1000#u64 restored0 (some s0)).mpr
    (DhcpEffect.Server.NewRun.made (sj := joined0) (sd := decl0) (spl := places0) (inside := 101#u64)
      (left := 0#u64) (lists := 2#u64) (need := 103#u64) (secs := 1#u64) (sb := rows0)
      (outside := 0#usize) (built := s0)
      (by scalar_tac) sound_ok rfl (by rw [joined0_len, joined_bytes]; scalar_tac) rfl
      pool_addresses_ok (by rw [decl0_len, rows_cast]; scalar_tac)
      (by rw [decl0_len, rows_cast]; exact u64_sub 101#u64 101#u64 0#u64 (by decide) (by decide))
      (by show 2#u64 * UScalar.cast .U64 (Slice.len pools0) = ok 2#u64
          rw [pools0_len, pools_cast]; exact u64_mul 2#u64 1#u64 2#u64 (by decide))
      rfl (u64_add 101#u64 2#u64 103#u64 (by decide))
      (by rw [places0_len, places_cast]; scalar_tac)
      (u64_div 1000#u64 1000#u64 1#u64 (by decide) rfl) rfl bindings_ok declined_ok outside_ok
      (by rw [outside_cast]; scalar_tac)
      (by rw [outside_cast, heads_cast]; exact built_places_exists.choose_spec))

/-! ## A tick of the real server -/

/-- `tick` by more milliseconds than the clock has left before `LIMIT`
reports no change and keeps `s0`. -/
theorem tick_ok : server.Server.tick mem s0 18446744073709551615#u64 = ok (false, s0) := by
  have hc : 18446744073709551615#u64 > 4611686018427386904#u64 := by scalar_tac
  have hnow : s0.now_ms = 1000#u64 := rfl
  exact DhcpEffect.Server.tick_late mem s0 _ _ (by
    rw [hnow]; exact u64_sub 4611686018427387904#u64 1000#u64 4611686018427386904#u64 (by simp) (by simp))
    hc

/-! ## The mutant: a tick that forgets every binding -/

def mutTick (_inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J)
    (_ms : U64) : Result (Bool × server.Server M B O D Pl J) :=
  ok (true, { s with bindings_len := 0#usize })

/-- RFC 2131 keeps an active binding across a tick: a server whose tick
forgets bindings breaks the statement on the one-tick run from `s0`. -/
theorem refutes_forget : ¬ (srvRunsRfc @mutTick) := by
  intro h
  have hrun := h mem (lawful _) (lawful _) (lawful _) (lawful _) (lawful _) cfg arenas0 1000#u64 restored0 s0 new_ok 1
    (fun i => if i = 0 then s0 else { s0 with bindings_len := 0#usize }) (fun _ => true)
    (fun _ => 0#u64) (fun _ => true) (fun _ => Slice.new U8) (fun _ => DhcpAddress.unspecified)
    (fun _ => Slice.new U8) (fun _ => .Silent) (fun _ => Slice.new U8) rfl
    (by intro i hi; obtain rfl : i = 0 := (by omega); rfl)
  obtain ⟨_, _, _, hticks⟩ := hrun
  have hmem := hticks _ (List.mem_filterMap.2 ⟨0, by simp, rfl⟩)
  have hkeep := hmem.1 (srvScoped cfg.pools.val row0.pool row0.key) (srvBinding row0)
  simp [Dhcp.ServerDb.active, mem, s0, s0_pre, arenas0, rows0_val, Dhcp.ltT, row0] at hkeep

/-! ## The witness -/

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
            ok (outcome i, st (i + 1), out' i)), True :=
  ⟨Unit, Slice server.Binding, Slice server.Offer, Slice server.Declined,
    Slice server.places.Place, Slice U8, mem, lawful _, lawful _, lawful _, lawful _, lawful _,
    cfg, arenas0, 1000#u64, restored0, s0, new_ok, 1, fun _ => s0, fun _ => true,
    fun _ => 18446744073709551615#u64, fun _ => false, fun _ => Slice.new U8,
      fun _ => DhcpAddress.unspecified,
    fun _ => Slice.new U8, fun _ => .Silent, fun _ => Slice.new U8, rfl,
    (fun i hi => by obtain rfl : i = 0 := (by omega); exact tick_ok), trivial⟩

end DhcpServerCheck
