import DhcpEngine.Record.Server.View

/-! # What `config::sound` establishes, as facts

`CfgOk c` is what a configuration `config::sound` accepts satisfies
(`DhcpServerReplyCfg.cfg_of_sound` reads the checks back as it): every
pool's mask is contiguous and not zero, its subnet number is its own under its
mask and no two pools overlap,
every configured parameter is a configuration code other than T1 and T2
whose value lies in `values` (`ParamOk`), the keys and classes lie in
`values` (`SpanIn`), the client identifiers the server keeps are at most
255 octets, the keepalive interval is at least two hours, 'sname' and
'file' fit their fields with no NUL, and the vendor rules and
`budget::fits` hold. The effect lemmas of the functions that read a sound
configuration take it as a premise. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView

namespace DhcpServerReplyCfg

/-- A span lies in `values`. -/
def SpanIn (values : Slice U8) (sp : server.config.Span) : Prop :=
  sp.start.val + sp.length.val ≤ values.val.length

/-- What `param_sound` checks of a configured parameter. -/
structure ParamOk (values : Slice U8) (code : U8) (sp : server.config.Span) : Prop where
  config : Dhcp.isConfigParam (oct code) = true
  not58 : code ≠ 58#u8
  not59 : code ≠ 59#u8
  inside : SpanIn values sp
  len : sp.length.val ≤ 255
  valid : ∀ s, server.config.octets values sp = ok s → dhcp.option_valid code s = ok true

/-- What `client_sound` checks of a client parameter row. -/
structure ClientOk (c : server.config.Config) (r : server.config.ClientParam) : Prop where
  pool : r.pool.val < c.pools.val.length
  key : SpanIn c.values r.key.octets
  param : ParamOk c.values r.code r.value

/-- What `class_sound` checks of a class parameter row. -/
structure ClassOk (values : Slice U8) (r : server.config.ClassParam) : Prop where
  class_ : SpanIn values r.class
  param : ParamOk values r.code r.value

/-- What `subnet_sound` checks of a subnet parameter row. -/
structure SubnetOk (c : server.config.Config) (r : server.config.SubnetParam) : Prop where
  pool : r.pool.val < c.pools.val.length
  param : ParamOk c.values r.code r.value

/-- The facts `sound` establishes. -/
structure CfgOk (c : server.config.Config) : Prop where
  mask : ∀ p ∈ c.pools.val, server.config.contiguous p.mask = ok true ∧ p.mask ≠ 0#u32
  network : ∀ i (hi : i < c.pools.val.length),
    (c.pools.val[i].network &&& c.pools.val[i].mask) = c.pools.val[i].network
  disjoint : ∀ i j (hi : i < c.pools.val.length) (hj : j < c.pools.val.length), i < j →
    (c.pools.val[i].network &&& c.pools.val[j].mask) ≠ c.pools.val[j].network ∧
    (c.pools.val[j].network &&& c.pools.val[i].mask) ≠ c.pools.val[i].network
  explicit : ∀ r ∈ c.explicit.val, ParamOk c.values r.code r.value
  clients : ∀ r ∈ c.clients.val, ClientOk c r
  classes : ∀ r ∈ c.classes.val, ClassOk c.values r
  subnets : ∀ r ∈ c.subnets.val, SubnetOk c r
  idmax : c.client_id_bytes_max.val ≤ 255
  keepalive : 7200 ≤ c.host.keepalive_interval_seconds.val
  sname : c.server_name.val.length ≤ 63 ∧ ∀ x ∈ c.server_name.val, x ≠ 0#u8
  file : c.boot_file.val.length ≤ 127 ∧ ∀ x ∈ c.boot_file.val, x ≠ 0#u8
  vendor : server.config.vendor_sound c = ok true
  fits : server.budget.fits c = ok true

end DhcpServerReplyCfg
