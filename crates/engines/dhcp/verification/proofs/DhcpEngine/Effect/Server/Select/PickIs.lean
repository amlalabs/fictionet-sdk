import DhcpEngine.Lemmas.Server.Select.Pick
import DhcpEngine.Effect.Server.Config.Octets
import DhcpEngine.Effect.Server.Table.SameOctets

/-! # `select::pick_is`, the one place proofs read it

`pick_is ctx pick value`: whether the pick holds the octets `value`
(`same_octets` of the octets it holds).

Form: straight-line (one outcome). `pick_is_spec` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerPicks

set_option autoImplicit false

namespace DhcpServerChoice

/-- The effect lemma of `select::pick_is`, on a pick whose octets can be
read. -/
theorem pick_is_spec (ctx : server.select.Context) (pk : server.select.Pick)
    (hok : PickOk ctx.config pk) (v : Slice U8) :
    server.select.pick_is ctx pk v =
      ok (decide (pickBytes ctx.config ctx.binding pk = some v.val)) := by
  unfold server.select.pick_is
  cases pk with
  | Nothing => simp [pickBytes]
  | Configured sp =>
    obtain ⟨s, hs, hsv⟩ := octets_eq ctx.config.values sp hok
    simp [hs, same_octets_eq, hsv, pickBytes, DhcpServerReplyCfg.spanList]
  | Stored st ln =>
    obtain ⟨i, s, hi, hs, hsv⟩ := stored_slice ctx.binding.octets st ln hok
    dsimp only
    rw [hi, bind_ok, hs, bind_ok, same_octets_eq, hsv]
    simp [pickBytes]
  | Default ln b =>
    obtain ⟨s, hs, hsv⟩ := default_slice b ln hok
    simp [hs, same_octets_eq, hsv, pickBytes]

end DhcpServerChoice
