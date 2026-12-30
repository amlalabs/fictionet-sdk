import DhcpEngine.Effect.Returns.Clone
import DhcpEngine.Effect.Returns.Below
import DhcpEngine.Effect.Returns.Encode
import DhcpEngine.Effect.Returns.Default
import DhcpEngine.Top.Rfc
import DhcpEngine.PublicReturns
import DhcpEngine.Effect.Returns.Queries
import DhcpEngine.Effect.Returns.BuildIn

/-! # Every DHCP client call returns over every public history -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

variable {B M O Q V W S : Type} (read : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)

theorem construction_returns : Construction inst :=
  fun calls _ b opened arenas => build_in_returns calls b opened arenas

theorem received_returns (payload : Total read.as_ref) (bytes : B) :
    Returns (Received.new read bytes) := by
  obtain ⟨sl, h⟩ := payload bytes
  obtain ⟨r, eq, _⟩ := DhcpEngineRfc.received_new_rfc _ read bytes sl h
  exact ⟨r, eq⟩

theorem queries_return (c : Client B M O Q V W S) : Queries read cl inst c where
  phase := phase_returns read cl inst c
  address := address_returns read cl inst c
  addresses := client_addresses_return read cl inst c
  queued := queued_returns read cl inst c
  wake := wake_returns read cl inst c
  fallback := fallback_row read cl inst c

theorem reached_clock (ops : Supplied read cl inst) {c : Client B M O Q V W S}
    (history : Reached read cl inst c) : Clock c := by
  induction history with
  | built _ _ _ made => exact built_clock made
  | cloned _ o q v w s run ih => exact clone_clock o q v w s ih run
  | step _ _ draws t e _ run ih => exact (step_returns ops draws ih t e).clock run
  | takeBelow _ _ draws t e m _ run ih => exact (below_returns ops draws ih t e m).clock run
  | takeAbove _ _ draws e input _ run ih => exact (above_returns ops draws ih e input).clock run
  | give _ _ draws e _ run ih => exact (give_returns ops draws ih e).clock run

theorem public_returns : PublicReturns read cl inst := by
  refine ⟨construction_returns inst, ?_⟩
  intro ops c history
  have h := reached_clock read cl inst ops history
  exact {
    toQueries := queries_return read cl inst c
    now := now_returns read cl inst h
    start_encode := start_encode_returns ops.values c
    encode := encode_returns ops.values c
    clone := fun o q v w s => clone_returns o q v w s inst ops.clone c
    step := fun _ draws t e => (step_returns ops draws h t e).returns
    take_below := fun _ draws t e m => (below_returns ops draws h t e m).returns
    take_above := fun _ draws e cmd => (above_returns ops draws h e cmd).returns
    give := fun _ draws e => (give_returns ops draws h e).returns }

end DhcpReturns
