import DhcpEngine.Record.Address
import DhcpEngine.Effect.Values.Span

/-! # The server's builder keeps what a program gives it

`builder_holds`: `Server::builder` keeps its limits and pools, and gives every setting the default
in its docs. `setters_store`: each method changes its one setting to its argument.
`allocator_stores`: `Builder::allocator` changes the allocator alone. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEffect (spanOf leaseSpan span_of lease_span)

set_option autoImplicit false

namespace DhcpServerBuilder

/-- `Server::builder`. -/
abbrev builder :=
  server.builder.ServerOwnedBorrowedBlockBindingBorrowedBlockOfferBorrowedBlockDeclinedBorrowedBlockPlaceBorrowedBlockU8BorrowedBlockPoolRowBorrowedBlockU8BorrowedBlockParamRowBorrowedBlockClientParamRowBorrowedBlockClassParamRowBorrowedBlockSubnetParamRowBorrowed.builder

/-- The settings that a program has not named: leases of 12 hours, at most 24, as long as the client
asks for; offers held for two minutes, and declined addresses for a day; client identifiers of up
to 64 octets, and four clients on one hardware address; the host's standard context; no list, no
name, no file. -/
structure Defaults (pools : Slice server.setup.Pool) (s : server.setup.Settings) : Prop where
  pools : s.pools = pools
  default_lease : s.default_lease = some { seconds := 43200#u64, nanoseconds := 0#u32 }
  maximum_lease : s.maximum_lease = some { seconds := 86400#u64, nanoseconds := 0#u32 }
  honors_requested_lease : s.honors_requested_lease = true
  offer_hold : s.offer_hold = { seconds := 120#u64, nanoseconds := 0#u32 }
  decline_probation : s.decline_probation = some { seconds := 86400#u64, nanoseconds := 0#u32 }
  client_id_bytes : s.client_id_bytes = 64#usize
  clients_per_hardware : s.clients_per_hardware = 4#usize
  client_parameters : s.client_parameters.val = []
  class_parameters : s.class_parameters.val = []
  subnet_parameters : s.subnet_parameters.val = []
  parameters : s.parameters.val = []
  recognized : s.recognized.val = []
  host : s.host = HostContext.STANDARD
  several_vendor_items : s.several_vendor_items = false
  unicasts_unconfigured : s.unicasts_unconfigured = false
  boot_server : s.boot_server.octets.val = [0#u8, 0#u8, 0#u8, 0#u8]
  server_name : s.server_name.val = []
  boot_file : s.boot_file.val = []
  bindings : s.bindings.val = []
  declined : s.declined.val = []

theorem builder_holds (limits : server.Limits) (pools : Slice server.setup.Pool) :
    ∃ b, builder limits pools = ok b ∧ b.limits = limits ∧ Defaults pools b.settings := by
  have half : 12#u64 * server.builder.HOUR_S = ok 43200#u64 := by
    simp only [server.builder.HOUR_S]; rfl
  have day : 24#u64 * server.builder.HOUR_S = ok 86400#u64 := by
    simp only [server.builder.HOUR_S]; rfl
  simp only
    [server.builder.ServerOwnedBorrowedBlockBindingBorrowedBlockOfferBorrowedBlockDeclinedBorrowedBlockPlaceBorrowedBlockU8BorrowedBlockPoolRowBorrowedBlockU8BorrowedBlockParamRowBorrowedBlockClientParamRowBorrowedBlockClassParamRowBorrowedBlockSubnetParamRowBorrowed.builder,
    half, day, DhcpAddress.unspecified_eq,
    fictionet_block.allocator.DEFAULT_ALLOCATOR, lift, bind_ok]
  refine ⟨_, rfl, rfl, ?_⟩
  constructor
  case boot_server =>
    change DhcpAddress.unspecified.octets.val = _
    decide +kernel
  all_goals rfl

variable {A : Type}

/-- `set`, called on `b`, changes the settings of `b` to `s` and nothing else. -/
def Sets (b : server.builder.Builder A)
    (set : server.builder.Builder A → Result (server.builder.Builder A))
    (s : server.setup.Settings) : Prop :=
  set b = ok { b with settings := s }

open server.builder.Builder in
theorem setters_store (b : server.builder.Builder A) :
    (∀ x, Sets b (·.default_lease x) { b.settings with default_lease := leaseSpan x }) ∧
    (∀ x, Sets b (·.maximum_lease x) { b.settings with maximum_lease := leaseSpan x }) ∧
    (∀ x, Sets b (·.honors_requested_lease x)
      { b.settings with honors_requested_lease := x }) ∧
    (∀ x, Sets b (·.offer_hold x) { b.settings with offer_hold := spanOf x }) ∧
    (∀ x, Sets b (·.decline_probation x)
      { b.settings with decline_probation := x.map spanOf }) ∧
    (∀ x, Sets b (·.client_id_bytes x) { b.settings with client_id_bytes := x }) ∧
    (∀ x, Sets b (·.clients_per_hardware x) { b.settings with clients_per_hardware := x }) ∧
    (∀ x, Sets b (·.client_parameters x) { b.settings with client_parameters := x }) ∧
    (∀ x, Sets b (·.class_parameters x) { b.settings with class_parameters := x }) ∧
    (∀ x, Sets b (·.subnet_parameters x) { b.settings with subnet_parameters := x }) ∧
    (∀ x, Sets b (·.parameters x) { b.settings with parameters := x }) ∧
    (∀ x, Sets b (·.recognized x) { b.settings with recognized := x }) ∧
    (∀ x, Sets b (·.host x) { b.settings with host := x }) ∧
    (∀ x, Sets b (·.several_vendor_items x) { b.settings with several_vendor_items := x }) ∧
    (∀ x, Sets b (·.unicasts_unconfigured x) { b.settings with unicasts_unconfigured := x }) ∧
    (∀ x, Sets b (·.boot_server x) { b.settings with boot_server := x }) ∧
    (∀ x, Sets b (·.server_name x) { b.settings with server_name := x }) ∧
    (∀ x, Sets b (·.boot_file x) { b.settings with boot_file := x }) ∧
    (∀ x, Sets b (·.bindings x) { b.settings with bindings := x }) ∧
    ∀ x, Sets b (·.declined x) { b.settings with declined := x } := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_1 => exact fun x => by simp [Sets, server.builder.Builder.default_lease, lease_span]
  case refine_2 => exact fun x => by simp [Sets, server.builder.Builder.maximum_lease, lease_span]
  case refine_4 => exact fun x => by simp [Sets, server.builder.Builder.offer_hold, span_of]
  case refine_5 =>
    rintro (_ | x)
    · rfl
    · simp [Sets, server.builder.Builder.decline_probation, span_of]
  all_goals exact fun _ => rfl

/-- `Builder::allocator` keeps the limits and every setting, and stores the allocator given here,
whatever the type of the one before. -/
theorem allocator_stores {A2 : Type} (cl : core.clone.Clone A2) (b : server.builder.Builder A)
    (a : A2) :
    server.builder.Builder.impl.allocator cl b a =
      ok { limits := b.limits, settings := b.settings, allocator := a } :=
  rfl

end DhcpServerBuilder
