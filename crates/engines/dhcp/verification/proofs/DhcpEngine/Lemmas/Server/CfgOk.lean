import DhcpEngine.Record.Server.View

/-! # A sound configuration

`CfgOk c` is what the server knows of the rows and rules it runs on: `Builder::build_in`
(`crates/engines/dhcp/src/server/builder.rs`) makes a server of no others
(`Step/Server/Restore.lean`), and no call changes them. Every pool is a subnet under a
contiguous mask with its leased addresses usable on it, and no two pools overlap; every
configured parameter is a configuration code other than T1 and T2 whose value lies in
`values`, is at most 255 octets and meets RFC 2132, its section 8.4 for option 43 included;
the leases are at least a second; the other rules are within their bounds; and every reply
the rules can make fits (`budget::fits`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerReplyCfg

/-- A subnet mask: ones, then zeros. -/
def Contiguous (m : U32) : Prop := ∃ k, k ≤ 32 ∧ m.val = 2 ^ 32 - 2 ^ k

/-- A pool a server can have. -/
structure PoolOk (p : server.config.PoolRow) : Prop where
  mask : Contiguous p.mask
  network : p.network &&& p.mask = p.network
  server : Dhcp.hostAddress (ip p.server_address) = true
  order : p.first.val ≤ p.last.val
  first : p.first &&& p.mask = p.network
  last : p.last &&& p.mask = p.network
  firstUsable : Dhcp.usableAddress (ip p.first) (some (ip p.mask)) = true
  lastUsable : Dhcp.usableAddress (ip p.last) (some (ip p.mask)) = true
  renewal : ∀ n, p.renewal_time = some (.Seconds n) → n.val < 4294967295
  rebinding : ∀ n, p.rebinding_time = some (.Seconds n) → n.val < 4294967295

/-- Two pools whose subnets share no address (`config::overlap` is false). -/
def Disjoint (a b : server.config.PoolRow) : Prop :=
  a.network &&& b.mask ≠ b.network ∧ b.network &&& a.mask ≠ a.network

/-- A span lies in `values`. -/
def SpanIn (values : Slice U8) (sp : server.config.Span) : Prop :=
  sp.start.val + sp.length.val ≤ values.val.length

/-- The octets of a span. -/
def spanList (values : List U8) (sp : server.config.Span) : List U8 :=
  (values.drop sp.start.val).take sp.length.val

/-- A configured parameter a reply can carry. -/
structure ParamOk (c : server.config.Config) (code : U8) (sp : server.config.Span) : Prop where
  config : Dhcp.isConfigParam (oct code) = true
  not58 : code ≠ 58#u8
  not59 : code ≠ 59#u8
  inside : SpanIn c.values sp
  len : sp.length.val ≤ 255
  valid : ∀ s, server.config.octets c.values sp = ok s → dhcp.option_valid code s = ok true
  vendor : ∀ s, server.config.octets c.values sp = ok s →
    server.config.vendor_value_sound c.rules.several_vendor_items code s = ok true

/-- A client parameter row. -/
structure ClientOk (c : server.config.Config) (r : server.config.ClientParamRow) : Prop where
  pool : r.pool.val < c.pools.val.length
  key : SpanIn c.values r.key.octets
  param : ParamOk c r.code r.value

/-- A class parameter row, in a code RFC 2132 defines. -/
structure ClassOk (c : server.config.Config) (r : server.config.ClassParamRow) : Prop where
  class_ : SpanIn c.values r.class
  defined : dhcp.option_defined r.code = ok true
  param : ParamOk c r.code r.value

/-- A subnet parameter row. -/
structure SubnetOk (c : server.config.Config) (r : server.config.SubnetParamRow) : Prop where
  pool : r.pool.val < c.pools.val.length
  param : ParamOk c r.code r.value

/-- A lease the server may give: at least a second, below the 0xffffffff that means
infinity. -/
def LeaseOk : Duration → Prop
  | .Seconds n => 1 ≤ n.val ∧ n.val < 4294967295
  | .Infinity => True

/-- 'sname' or 'file': at most `most` octets, none zero. -/
structure TextOk (values : Slice U8) (sp : server.config.Span) (most : Nat) : Prop where
  inside : SpanIn values sp
  short : sp.length.val ≤ most
  text : ∀ x ∈ spanList values.val sp, x ≠ 0#u8

/-- The settings that are no lists. -/
structure RulesOk (values : Slice U8) (r : server.config.Rules) : Prop where
  defaultLease : LeaseOk r.default_lease
  maximumLease : LeaseOk r.maximum_lease
  leaseOrder : dur_le r.default_lease r.maximum_lease = ok true
  offerHold : r.offer_hold_ms.val ≤ 2 ^ 62
  probation : ∀ s, r.decline_probation_s = some s → s.val ≤ 2 ^ 62
  clientIdBytes : r.client_id_bytes.val ≤ 255
  keepalive : 7200 ≤ r.host.keepalive_interval_seconds.val
  sname : TextOk values r.server_name 63
  file : TextOk values r.boot_file 127

/-- The rows and the rules of a configuration that a server runs on. -/
structure CfgRows (c : server.config.Config) : Prop where
  pools : ∀ p ∈ c.pools.val, PoolOk p
  disjoint : ∀ i j (hi : i < c.pools.val.length) (hj : j < c.pools.val.length), i < j →
    Disjoint c.pools.val[i] c.pools.val[j]
  explicit : ∀ r ∈ c.explicit.val, ParamOk c r.code r.value
  clients : ∀ r ∈ c.clients.val, ClientOk c r
  classes : ∀ r ∈ c.classes.val, ClassOk c r
  subnets : ∀ r ∈ c.subnets.val, SubnetOk c r
  rules : RulesOk c.values c.rules

/-- A configuration a server runs on: every reply fits, too. -/
structure CfgOk (c : server.config.Config) : Prop extends CfgRows c where
  fits : server.budget.fits c = ok (.Ok ())

theorem LeaseOk.ne_zero {d : Duration} (h : LeaseOk d) : d ≠ .Seconds 0#u32 := by
  rintro rfl
  simpa using h.1

theorem LeaseOk.ne_max {d : Duration} (h : LeaseOk d) : d ≠ .Seconds 4294967295#u32 := by
  rintro rfl
  simpa using h.2

/-- Row `i` of the pools is a pool a server can have. -/
theorem CfgOk.pool {c : server.config.Config} (h : CfgOk c) {i : Nat}
    (hi : i < c.pools.val.length) : PoolOk c.pools.val[i] :=
  h.pools _ (List.getElem_mem hi)

/-- A pool row is named by its subnet number. -/
theorem CfgOk.network_inj {c : server.config.Config} (h : CfgOk c) {i j : Nat}
    (hi : i < c.pools.val.length) (hj : j < c.pools.val.length)
    (he : c.pools.val[i].network = c.pools.val[j].network) : i = j := by
  rcases Nat.lt_trichotomy i j with hij | hij | hij
  · exact absurd (by rw [he]; exact (h.pool hj).network) (h.disjoint i j hi hj hij).1
  · exact hij
  · exact absurd (by rw [← he]; exact (h.pool hi).network) (h.disjoint j i hj hi hij).1

end DhcpServerReplyCfg
