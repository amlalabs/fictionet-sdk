import IpLayer.Effect.HostNew
import IpLayer.Effect.New
import IpLayer.Lemmas.Build
import IpLayer.Lemmas.LayoutFits
import IpLayer.Lemmas.Reassemble.AllMarkedLoop
import IpLayer.Top.Layout

/-! # `Ip::new` makes a layer

`Ip::new` checks the settings, the limits and the arenas, and makes a layer when all three pass
(`new_makes`), on any memory that can be read and written. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {config : Config} {limits : memory.Limits} {layout : memory.Layout}
  {arenas : memory.Arenas M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A table of any memory is taken and filled. -/
private theorem filled {X T : Type} {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (law : Machines.Storage.SliceLawful r m) (clone : core.clone.Clone T) (copies : ∀ v, clone.clone v = ok v)
    (x : X) (v : T) :
    ∃ read s back after, r.as_ref x = ok read ∧ m.as_mut x = ok (s, back) ∧ core.slice.Slice.fill clone s v = ok after := by
  obtain ⟨s, back, there⟩ := law.fields_at x
  obtain ⟨after, run, _⟩ := IpLayerBuild.slice_fill_len clone copies s v
  exact ⟨s, s, back, after, there.ref_eq, there.mut_eq, run⟩

/-- On settings, limits and arenas that pass, with the payload limits of the MTU. -/
theorem new_makes (laws : MemLaws mem) (settings : config_valid config = ok true)
    (valid : memory.limits_valid limits config.mtu = ok true) (laid : memory.layout limits = ok layout)
    (fit : memory.Arenas.fit mem arenas layout = ok true) {payload : U32 × U32}
    (payloads : payload_limits config.mtu = ok payload) :
    ∃ ip, Ip.new mem config limits arenas = ok (some ip) ∧ ip.host.payload_max = payload := by
  obtain ⟨_, _, _, _, _, messages, fillMessages⟩ :=
    filled laws.lawM icmp.Message.Insts.CoreCloneClone (fun _ => rfl) arenas.messages icmp.NO_MESSAGE
  obtain ⟨_, _, _, _, _, a4, fillA4⟩ := filled laws.law4 Cidr4.Insts.CoreCloneClone (fun _ => rfl) arenas.addresses4 NO_CIDR4
  obtain ⟨_, _, _, _, _, a6, fillA6⟩ := filled laws.law6 Cidr6.Insts.CoreCloneClone (fun _ => rfl) arenas.addresses6 NO_CIDR6
  obtain ⟨_, _, _, _, _, r4, fillR4⟩ :=
    filled laws.lawR4 routes.Route4.Insts.CoreCloneClone (fun _ => rfl) arenas.routes4 routes.NO_ROUTE4
  obtain ⟨_, _, _, _, _, r6, fillR6⟩ :=
    filled laws.lawR6 routes.Route6.Insts.CoreCloneClone (fun _ => rfl) arenas.routes6 routes.NO_ROUTE6
  obtain ⟨_, _, _, _, readP4, p4, fillP4⟩ :=
    filled laws.lawP4 PathMtu4.Insts.CoreCloneClone (fun _ => rfl) arenas.path_mtu4 NO_PMTU4
  obtain ⟨_, _, _, _, readP6, p6, fillP6⟩ :=
    filled laws.lawP6 Pmtu6.Insts.CoreCloneClone (fun _ => rfl) arenas.path_mtu6 NO_PMTU6
  obtain ⟨limit, limited⟩ : ∃ limit, icmp.Limit.new = ok limit := ⟨_, rfl⟩
  have sizes := layout_of laid
  obtain ⟨_, _, _, suits⟩ := IpLayerLimitsValid.limits_valid_true.mp valid
  obtain ⟨most, leaves, _⟩ := Library.ok_of_spec (Usize.sub_spec (x := layout.messages) (y := layout.slots) (by
    rw [sizes.messages, sizes.slots]; exact Nat.le_of_lt suits.messagesPast))
  obtain ⟨owedNew, owed⟩ : ∃ owed, icmp.Icmp.new mem arenas.messages arenas.message_bytes layout = ok owed := by
    unfold icmp.Icmp.new
    rw [leaves, bind_ok, messages, bind_ok, Std.uncurry_apply_pair, fillMessages, bind_ok]
    exact ⟨_, rfl⟩
  obtain ⟨_, host, payload_eq⟩ : ∃ host, Host.new mem config arenas.addresses4 arenas.addresses6 arenas.routes4
      arenas.routes6 owedNew (arenas.path_mtu4, arenas.path_mtu6) = ok host ∧ host.payload_max = payload := by
    rw [IpEffect.host_new_eq]
    simp only [limited, payloads, a4, fillA4, a6, fillA6, r4, fillR4, r6, fillR6, readP4, readP6, p4, fillP4, p6, fillP6,
      bind_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨slots, _, slotsRead⟩ := laws.lawSl.fields_at arenas.slots
  obtain ⟨octets, _, octetsRead⟩ := laws.lawRe.fields_at arenas.reassembly
  obtain ⟨bytes, _, bytesRead⟩ := laws.lawB.fields_at arenas.message_bytes
  cases IpEffect.arenas_fit_to_run mem arenas layout true fit with
  | fits _ _ _ _ _ _ _ _ slotsHere slotsRoom _ _ _ _ _ _ _ _ _ _ =>
  obtain ⟨_, reasm⟩ := IpLayerReassemble.reasm_new_spec mem ⟨laws.lawSl, laws.lawRe⟩ arenas.reassembly arenas.slots layout
    (by have := sizes.data_max; omega) (by have := sizes.data_max; omega)
    (by rw [sizes.slots]; have := suits.slotsPos; scalar_tac)
    ⟨_, slotsHere, by have : ¬ _ < layout.slots.val := slotsRoom; exact Nat.le_of_not_lt this⟩
    ⟨octets, octetsRead.ref_eq, by
      rw [sizes.slots]
      exact Nat.succ_mul .. ▸ (IpLayerLayoutFits.layout_fits laid fit octetsRead.ref_eq bytesRead.ref_eq).1⟩
    (IpLayerHost.hostOf config [] ⟨[], [], []⟩ [] [])
  exact ⟨_, IpEffect.ip_new_of_run _ _ _ _ _
    (.created (ip := ⟨_, _, _, _, _⟩) valid laid fit owed host reasm.ok_eq rfl rfl rfl rfl rfl settings), payload_eq⟩

/-- And none on arenas that are too short. -/
theorem new_none_unfit (settings : config_valid config = ok true)
    (valid : memory.limits_valid limits config.mtu = ok true) (laid : memory.layout limits = ok layout)
    (unfit : memory.Arenas.fit mem arenas layout = ok false) : Ip.new mem config limits arenas = ok none :=
  IpEffect.ip_new_of_run _ _ _ _ _ (.unfit valid laid unfit settings)

/-- Nor on limits that do not suit the MTU. -/
theorem new_none_invalid (settings : config_valid config = ok true)
    (invalid : memory.limits_valid limits config.mtu = ok false) : Ip.new mem config limits arenas = ok none :=
  IpEffect.ip_new_of_run _ _ _ _ _ (.invalid invalid settings)

end IpLayerTop
