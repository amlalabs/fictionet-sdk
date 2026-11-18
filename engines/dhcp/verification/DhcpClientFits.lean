import DhcpClientStart

/-! # Every sound configuration a machine holds is a Rust configuration

`configOf c` is a Rust `ClientConfig` built from the spec configuration
`c`, and `configures_of_fits` proves that it is `c` (`Configures`), with
the capacities `usizeOf c.offerCapacity` and `usizeOf c.outputCapacity`,
whenever `c` fits a machine (`ClientConfig.Fits`, owner decision 1).
`supported_of_fits`: a sound configuration that fits is `Supported`, the
exact condition under which `Client::new` accepts it (`new_starts`).

The conversions here are total (out-of-range values wrap or truncate);
each one is proved to give back the spec value when the value fits. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpClient

/-! ## Numbers -/

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rcases System.Platform.numBits_eq with hb | hb <;> simp [Usize.max, Usize.numBits, hb]

/-- A count as a translated `usize`, modulo 2^32. -/
theorem usize_bits_ge : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by
  rcases System.Platform.numBits_eq with hb | hb <;> simp [UScalarTy.Usize_numBits_eq, hb]

def usizeOf (n : Nat) : Usize := Usize.ofNatCore (n % 2 ^ 32) (by
  have : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have := usize_bits_ge
  omega)

theorem usizeOf_val {n : Nat} (h : n < 2 ^ 32) : (usizeOf n).val = n := by
  rw [usizeOf, Usize.ofNatCore_val_eq]
  exact Nat.mod_eq_of_lt h

/-- A spec IPv4 address as a translated `u32`. -/
def u32Of (x : UInt32) : U32 := UScalar.ofNat x.toNat (by
  have := x.toNat_lt; simp only [UScalar.cMax, UScalar.rMax, U32.rMax]; omega)

theorem w32_u32Of (x : UInt32) : w32 (u32Of x) = x := by
  simp [w32, u32Of, UScalar.ofNat]

/-- A spec 16-bit value as a translated `u16`. -/
def u16Of (x : UInt16) : U16 := UScalar.ofNat x.toNat (by
  have := x.toNat_lt; simp only [UScalar.cMax, UScalar.rMax, U16.rMax]; omega)

theorem w16_u16Of (x : UInt16) : w16 (u16Of x) = x := by
  simp [w16, u16Of, UScalar.ofNat]

/-- A natural number as a translated `u64`, modulo 2^64. -/
def u64Of (n : Nat) : U64 := UScalar.ofNat (n % 2 ^ 64) (by
  have : n % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by decide)
  simp only [UScalar.cMax, UScalar.rMax, U64.rMax]; omega)

theorem u64Of_val {n : Nat} (h : n < 2 ^ 64) : (u64Of n).val = n := by
  simp [u64Of, UScalar.ofNat]
  simpa using h

theorem map_u64Of {o : Option Nat} (h : ∀ t ∈ o, t < 2 ^ 64) : (o.map u64Of).map (·.val) = o := by
  cases o with
  | none => rfl
  | some t => simp [u64Of_val (h t rfl)]

/-- A natural number as a translated `u32`, modulo 2^32. -/
def u32OfNat (n : Nat) : U32 := UScalar.ofNat (n % 2 ^ 32) (by
  have : n % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [UScalar.cMax, UScalar.rMax, U32.rMax]; omega)

theorem u32OfNat_val {n : Nat} (h : n < 2 ^ 32) : (u32OfNat n).val = n := by
  simp [u32OfNat, UScalar.ofNat]
  simpa using h

/-- A 32-bit signed value as a translated `i32` (zero when out of range). -/
def i32Of (n : Int) : I32 :=
  if h : -2 ^ 31 ≤ n ∧ n < 2 ^ 31 then I32.ofIntCore n (by simpa using h) else 0#i32

theorem i32Of_val {n : Int} (h : -2 ^ 31 ≤ n ∧ n < 2 ^ 31) : (i32Of n).val = n := by
  simp only [i32Of, h, and_self, ↓reduceDIte]
  exact I32.ofInt_val_eq _

/-! ## Lists -/

/-- A list as a translated vector, truncated to 2^32 - 1 elements. -/
def vecOf {α : Type} (l : List α) : alloc.vec.Vec α :=
  .from (l.take (2 ^ 32 - 1)) (by have := usize_max_ge; simp only [List.length_take]; omega)

open DhcpEngineSpec.Interface (ListFits DurationFits)

theorem vecOf_val {α : Type} {l : List α} (h : ListFits l) : (vecOf l).val = l := by
  simp only [vecOf, alloc.vec.Vec.from_val]
  exact List.take_of_length_le (by unfold ListFits at h; omega)

theorem vecOf_map {α β : Type} {l : List α} (f : α → β) (h : ListFits l) :
    (vecOf (l.map f)).val = l.map f :=
  vecOf_val (by unfold ListFits at *; simpa using h)

theorem map_eq_self {α : Type} {f : α → α} {l : List α} (h : ∀ x ∈ l, f x = x) :
    l.map f = l := by
  conv => rhs; rw [← List.map_id l]
  exact List.map_congr_left h

/-- Octets as a translated octet vector. -/
def bytesOf (l : List UInt8) : alloc.vec.Vec U8 := vecOf (l.map DhcpRead.toW)

theorem octs_bytesOf {l : List UInt8} (h : ListFits l) : octs (bytesOf l) = l := by
  rw [octs, bytesOf, vecOf_map _ h]
  simp [w8, Function.comp_def]

/-! ## Values -/

/-- The octet RFC 2132 section 8.7 gives a node type. -/
def nodeTypeOf : Dhcp.NodeType → U8
  | .b => 1#u8
  | .p => 2#u8
  | .m => 4#u8
  | .h => 8#u8

theorem nodeType_nodeTypeOf (t : Dhcp.NodeType) : nodeType (nodeTypeOf t) = t := by
  cases t <;> rfl

/-- A spec option value as a translated one. -/
def valueOf' : DhcpEngineSpec.Value → fictionet_engine_dhcp.Value
  | .addr a => .Addr (u32Of a)
  | .addrs l => .Addrs (vecOf (l.map u32Of))
  | .addrPairs l => .AddrPairs (vecOf (l.map fun p => (u32Of p.1, u32Of p.2)))
  | .i32 n => .I32 (i32Of n)
  | .u32 n => .U32 (u32Of n)
  | .u16 n => .U16 (u16Of n)
  | .u8 n => .U8 (DhcpRead.toW n)
  | .flag b => .Flag b
  | .text s => .Text (bytesOf s)
  | .opaque s => .Opaque (bytesOf s)
  | .u16s l => .U16s (vecOf (l.map u16Of))
  | .nodeType t => .NodeType (nodeTypeOf t)

theorem value_valueOf' {v : DhcpEngineSpec.Value} (h : v.Fits) : value (valueOf' v) = v := by
  cases v with
  | addrs l =>
    simp only [value, valueOf', vecOf_map _ h, List.map_map]
    exact congrArg _ (map_eq_self fun a _ => w32_u32Of a)
  | addrPairs l =>
    simp only [value, valueOf', vecOf_map _ h, List.map_map]
    exact congrArg _ (map_eq_self fun p _ => by simp [w32_u32Of])
  | i32 n => simp [value, valueOf', i32Of_val h]
  | text s => simp [value, valueOf', octs_bytesOf h]
  | «opaque» s => simp [value, valueOf', octs_bytesOf h]
  | u16s l =>
    simp only [value, valueOf', vecOf_map _ h, List.map_map]
    exact congrArg _ (map_eq_self fun a _ => w16_u16Of a)
  | nodeType t => simp [value, valueOf', nodeType_nodeTypeOf]
  | addr a => simp [value, valueOf', w32_u32Of]
  | u32 n => simp [value, valueOf', w32_u32Of]
  | u16 n => simp [value, valueOf', w16_u16Of]
  | u8 n => simp [value, valueOf', w8]
  | flag b => rfl

/-- A spec parameter as a translated one. -/
def parameterOf (p : DhcpEngineSpec.Parameter) : fictionet_engine_dhcp.Parameter :=
  ⟨DhcpRead.toW p.code, valueOf' p.value⟩

theorem parameter_parameterOf {p : DhcpEngineSpec.Parameter} (h : p.value.Fits) :
    parameter (parameterOf p) = p := by
  simp [parameter, parameterOf, w8, value_valueOf' h]

/-- A spec duration as a translated one. -/
def durationOf : Dhcp.Duration → fictionet_engine_dhcp.Duration
  | .seconds n => .Seconds (u32OfNat n)
  | .infinity => .Infinity

theorem dur_durationOf {d : Dhcp.Duration} (h : DurationFits d) : dur (durationOf d) = d := by
  cases d with
  | seconds n => simp [dur, durationOf, u32OfNat_val (show n < 2 ^ 32 from h)]
  | infinity => rfl

/-- A spec transaction identifier policy as a translated one. -/
def policyOf : DhcpEngineSpec.XidPolicy → XidPolicy
  | .random => .Random
  | .sequential => .Sequential
  | .reuse => .Reuse

theorem policy_policyOf (p : DhcpEngineSpec.XidPolicy) : policy (policyOf p) = p := by
  cases p <;> rfl

/-- A spec host context as a translated one. -/
def hostContextOf (ctx : DhcpHostDefaults.Context) : HostContext :=
  ⟨ctx.ethernet, ctx.tcpKeepalive, ctx.routerDiscovery, ctx.multicast,
    u32Of ctx.keepaliveInterval.val⟩

theorem hostContextOf_corresponds (ctx : DhcpHostDefaults.Context) :
    HostCorresponds (hostContextOf ctx) ctx :=
  ⟨rfl, rfl, rfl, rfl, (w32_u32Of _).symm⟩

/-! ## The configuration -/

/-- The Rust configuration for the spec configuration `c`. -/
def configOf (c : DhcpEngineSpec.ClientConfig) : ClientConfig where
  htype := DhcpRead.toW c.htype
  hw_addr := bytesOf c.hwAddr
  client_id := c.clientId.map bytesOf
  prl := c.prl.map bytesOf
  vendor_class := c.vendorClass.map bytesOf
  requested_ip := c.requestedIp.map u32Of
  requested_lease := c.requestedLease.map durationOf
  known_server := c.knownServer.map u32Of
  maximum_size := u16Of c.maximumSize
  can_receive_unconfigured_unicast := c.canReceiveUnconfiguredUnicast
  defaults := vecOf (c.defaults.map parameterOf)
  host := hostContextOf c.hostContext
  recognized_vendors := vecOf (c.recognizedVendors.map bytesOf)
  acceptable_servers := c.acceptableServers.map fun l => vecOf (l.map u32Of)
  required_offer_parameters := vecOf (c.requiredOfferParameters.map DhcpRead.toW)
  minimum_offer_lease := durationOf c.minimumOfferLease
  collect_milliseconds := u64Of c.collectMilliseconds
  request_attempts := u64Of c.requestAttempts
  reboot_fallback := c.rebootFallback
  transaction_identifiers := policyOf c.transactionIdentifiers
  retransmission_identifiers := policyOf c.retransmissionIdentifiers

theorem map_bytesOf {o : Option (List UInt8)} (h : ∀ l ∈ o, ListFits l) :
    (o.map bytesOf).map octs = o := by
  cases o with
  | none => rfl
  | some l => simp [octs_bytesOf (h l rfl)]

/-- A sound configuration that fits a machine is the Rust configuration
`configOf c`, with capacities `usizeOf c.offerCapacity` and
`usizeOf c.outputCapacity`. -/
theorem configures_of_fits {c : DhcpEngineSpec.ClientConfig} (hs : c.Sound) (hf : c.Fits) :
    Configures (usizeOf c.offerCapacity) (usizeOf c.outputCapacity) (configOf c) c := by
  obtain ⟨hid, hprl, hvc, hrl, hdv, hdl, hrv, hrvs, has, hrop, hmol, hcol, hatt, hini, hret,
    hoff, hout⟩ := hf
  have hhw : ListFits c.hwAddr := by unfold ListFits; have := hs.1; omega
  exact {
    htype := by simp [configOf, w8]
    hwAddr := (octs_bytesOf hhw).symm
    clientId := (map_bytesOf hid).symm
    prl := (map_bytesOf hprl).symm
    vendorClass := (map_bytesOf hvc).symm
    requestedIp := by cases h : c.requestedIp <;> simp [configOf, h, w32_u32Of]
    requestedLease := by
      cases h : c.requestedLease with
      | none => simp [configOf, h]
      | some d => simp [configOf, h, dur_durationOf (hrl d h)]
    knownServer := by cases h : c.knownServer <;> simp [configOf, h, w32_u32Of]
    maximumSize := (w16_u16Of _).symm
    unicast := rfl
    recognizedVendors := by
      simp only [configOf, vecOf_map _ hrv, List.map_map]
      exact (map_eq_self fun v hv => octs_bytesOf (hrvs v hv)).symm
    acceptableServers := by
      cases h : c.acceptableServers with
      | none => simp [configOf, h]
      | some l =>
        simp only [configOf, h, Option.map_some, vecOf_map _ (has l h), List.map_map]
        exact congrArg some (map_eq_self fun a _ => w32_u32Of a).symm
    requiredOfferParameters := by
      simp only [configOf, vecOf_map _ hrop, List.map_map]
      exact (map_eq_self fun x _ => by simp [w8]).symm
    minimumOfferLease := (dur_durationOf hmol).symm
    collectMilliseconds := (u64Of_val (by omega)).symm
    requestAttempts := (u64Of_val hatt).symm
    rebootFallback := rfl
    transactionIdentifiers := (policy_policyOf _).symm
    retransmissionIdentifiers := (policy_policyOf _).symm
    initialRetry := hini
    retry := hret
    offerCapacity := (usizeOf_val hoff).symm
    outputCapacity := (usizeOf_val (by omega)).symm
    defaults := by
      simp only [configOf, vecOf_map parameterOf (l := c.defaults) (by unfold ListFits; omega),
        List.map_map]
      exact (map_eq_self fun p hp => parameter_parameterOf (hdv p hp)).symm
    host := hostContextOf_corresponds _ }

/-- A sound configuration that fits a machine is `Supported`. -/
theorem supported_of_fits {c : DhcpEngineSpec.ClientConfig} (hs : c.Sound) (hf : c.Fits) :
    Supported c :=
  ⟨hs, by have := hf.2.2.2.2.2.2.2.2.2.2.2.1; omega,
    by have := hf.2.2.2.2.2.1; have := usize_max_ge; omega⟩

end DhcpClient
