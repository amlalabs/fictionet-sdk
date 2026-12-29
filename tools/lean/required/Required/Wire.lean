import RestsOnFoundations
import WireProofs.Top.Clone
import WireProofs.Top.Refines

/-! The release theorems of the library `wire`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  NetRefines.new_represents
  NetRefines.translated_refines
  NetRefines.delivery_origin
  NetRefines.no_gateway_routes
  NetRefines.config_fixed
  NetRefines.memory_bound
  NetRefines.held_counted
  NetRefines.held_bytes_bound
  NetRefines.trusted_fixed
  NetRefines.untrusted_cannot_move_trusted
  NetRefines.realizes
  NetRefines.gateway_reachable
  NetRefines.fair_gateway_execution
  RouterClone.network_copies
