import DhcpEngine.Record.Build
import DhcpEngine.Effect.Server.Returns.Layout
import DhcpEngine.Lemmas.Server.Encode

/-! # The settings of the checks

`sample`: one pool on 192.168.0.0/24 that leases .100 to .200, the server at .1, no parameters,
option 43 values of several items (RFC 2132 section 8.4), and one stored binding (`row0`): the
client with the Ethernet address 02:02:02:02:02:02 holds 192.168.0.100 on a lease without end. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerCheck

/-- 192.168.0.0/24, the server at .1, leasing .100 to .200. -/
def pool : server.setup.Pool where
  network := { address := .V4 (DhcpAddress.addr 3232235520#u32).octets, length := 24#u8 }
  server_address := DhcpAddress.addr 3232235521#u32
  first := DhcpAddress.addr 3232235620#u32
  last := DhcpAddress.addr 3232235720#u32
  authority := .Extends
  renewal_time := none
  rebinding_time := none

/-- The row that the server keeps of `pool`. -/
def poolRow : server.config.PoolRow where
  network := 3232235520#u32
  mask := 4294967040#u32
  server_address := 3232235521#u32
  first := 3232235620#u32
  last := 3232235720#u32
  authority := .Extends
  renewal_time := none
  rebinding_time := none

/-- The client's binding: 192.168.0.100 on the pool, a lease without end. -/
def row0 : server.Binding where
  pool := 0#usize
  key := DhcpBuild.key (htype := 1#u8) (length := 6#usize) (octets := Array.repeat 255#usize 2#u8)
  hardware := server.Hardware.EMPTY
  address := DhcpAddress.addr 3232235620#u32
  expires_s := none
  state := .Live
  params := server.Params.EMPTY

def rows0 : Slice server.Binding := Slice.from [row0] (by scalar_tac)

/-- An hour's lease, and a day's at most; an offer is held for a minute. -/
def settings : server.setup.Settings where
  pools := Slice.from [pool] (by scalar_tac)
  default_lease := some { seconds := 3600#u64, nanoseconds := 0#u32 }
  maximum_lease := some { seconds := 86400#u64, nanoseconds := 0#u32 }
  honors_requested_lease := true
  offer_hold := { seconds := 60#u64, nanoseconds := 0#u32 }
  decline_probation := none
  client_id_bytes := 64#usize
  clients_per_hardware := 1#usize
  client_parameters := Slice.new _
  class_parameters := Slice.new _
  subnet_parameters := Slice.new _
  parameters := Slice.new _
  recognized := Slice.new _
  host := DhcpBuild.hostContext (ethernet := true)
  several_vendor_items := true
  unicasts_unconfigured := true
  boot_server := DhcpAddress.addr 0#u32
  server_name := Slice.new _
  boot_file := Slice.new _
  bindings := rows0
  declined := Slice.new _

def sample : server.builder.Builder Unit :=
  { limits := { leases := 1#usize, offers := 1#usize, declined := 0#usize }, settings
    allocator := () }

theorem prefixes : ∀ p ∈ sample.settings.pools.val, ∀ octets, p.network.address = .V4 octets →
    p.network.length.val ≤ 32 := by
  simp [sample, settings, pool]

/-- The pool leases 101 addresses, .100 to .200. -/
theorem leased : DhcpServerSetup.leasedCount sample.settings.pools.val = 101 := by
  simp [DhcpServerSetup.leasedCount, sample, settings, pool]

theorem layout_run : ∃ l, sample.layout = ok (.Ok l) ∧ l.values.val = 0 := by
  have none_ : DhcpServerSetup.valueBytes sample.settings = 0 := by
    simp [DhcpServerSetup.valueBytes, sample, settings]
  obtain ⟨-, large⟩ | ⟨l, layout, values⟩ := DhcpServerSetup.layout_cases sample
  · rw [leased, none_] at large
    have := DhcpEncode.usize_max_ge_2_32
    simp [sample, settings] at large
    omega
  · exact ⟨l, layout, values.trans none_⟩

end DhcpServerCheck
