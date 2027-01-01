import FictionetEngineDhcp.Groups.builder_Builder_build_in
import DhcpEngine.Effect.Builder.Checks
import DhcpEngine.Effect.Queue.Queued
import DhcpEngine.Effect.Dhcp.Limits

/-! # The client `Builder::build_in` makes

`Made` is all a proof reads of it: a stopped client that holds nothing, on
the memory the program brought, with a copy of the settings. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {A B M O Q V W S : Type}

/-- A client as the builder leaves it, with `N` places for outputs. -/
structure Made (inst : Memory M B O Q V W S) (s : setup.Settings) (N : Nat)
    (vals : Slice U8) (c : Client B M O Q V W S) : Prop where
  settings : ∃ waits, Copied s waits c.config vals.val ∧ Checked s waits
  values : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals
  queue : Queued inst N c.outputs []
  scratch_room : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref c.scratch = ok sc →
    sc.val.length = 65507
  now : c.now = 0#u64
  next_at : c.next_at = none
  phase : c.phase = .Stopped
  last_xid : c.last_xid = none
  entropy_index : c.entropy_index = 0#u64
  tries : c.tries = 0#u64
  started_at : c.started_at = 0#u64
  request_at : c.request_at = 0#u64
  known_tried : c.known_tried = false
  reboot_rejected : c.reboot_rejected = false
  inform_address : c.inform_address = none
  offer_count : c.offer_count = 0#usize
  lease : c.lease = none
  candidate : c.candidate = none
  chosen : c.chosen = none
  remembered : c.remembered = none

theorem table_ok {t : builder.Table} {n m : Usize} (run : builder.table t n m = ok (.Ok ())) :
    n = m := by
  unfold builder.table at run
  split at run
  · assumption
  · simp at run

/-- `builder.Builder.build_in`, when it makes a client. -/
theorem build_in_ok {opened : fictionet_core.Time} {inst : Memory M B O Q V W S}
    (outputs : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
      inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst)
    (values : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
    {b : builder.Builder A} {arenas : Arenas B M O Q V W S} {c : Client B M O Q V W S}
    (run : builder.Builder.build_in inst b opened arenas = ok (.Ok c)) :
    ∃ N vals, Made inst b.settings N vals c ∧ c.config.opened_ms.val = opened.micros.val / 1000 := by
  unfold builder.Builder.build_in at run
  obtain ⟨waits, checked, run⟩ := try_ok run
  obtain ⟨needed, layout, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨slots, slots_, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨_, -, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, -, run⟩ := try_ok run
  obtain ⟨scratch, scratch_, run⟩ := bind_eq_ok.mp run
  obtain ⟨_, room, client⟩ := try_ok run
  have room : scratch.val.length = 65507 := by
    unfold builder.Builder.layout at layout
    obtain ⟨_, -, layout⟩ := bind_eq_ok.mp layout
    have := congrArg UScalar.val (table_ok room)
    rw [← ok_inj layout] at this
    exact this.trans max_message_val
  unfold builder.client at client
  obtain ⟨old, back, -, write, kept⟩ := values arenas.values
  rw [write, bind_ok, uncurry_apply_pair] at client
  obtain ⟨⟨rows, rows_back⟩, -, client⟩ := bind_eq_ok.mp client
  rw [uncurry_apply_pair] at client
  dsimp only at client
  split at client
  · simp at client
  split at client
  · simp at client
  obtain ⟨_, -, client⟩ := try_ok client
  obtain ⟨⟨cfg, vals, rows'⟩, store, client⟩ := bind_eq_ok.mp client
  simp only [uncurry_apply_pair] at client
  obtain ⟨origin, copied, same⟩ := store_ok store
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨q, new, client⟩ := bind_eq_ok.mp client
  obtain ⟨q', new', holds⟩ := RingProofs.new_spec outputs slots_
  obtain rfl := ok_inj (new.symm.trans new')
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain ⟨_, -, client⟩ := bind_eq_ok.mp client
  obtain rfl := core.result.Result.Ok.inj (ok_inj client)
  exact ⟨slots.val.length, vals, {
    settings := ⟨waits, copied, checked_ok checked⟩
    values := kept vals same
    queue := ⟨outputs, holds⟩
    scratch_room := fun sc view => ok_inj (scratch_.symm.trans view) ▸ room
    now := rfl, next_at := rfl, phase := rfl, last_xid := rfl, entropy_index := rfl
    tries := rfl, started_at := rfl
    request_at := rfl, known_tried := rfl, reboot_rejected := rfl, inform_address := rfl
    offer_count := rfl, lease := rfl, candidate := rfl, chosen := rfl, remembered := rfl }, origin⟩

end DhcpEffect
