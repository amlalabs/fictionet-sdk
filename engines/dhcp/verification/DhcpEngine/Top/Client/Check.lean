import DhcpEngine.Effect.Client.Layout
import DhcpEngine.Effect.Client.New
import DhcpEngine.Effect.Client.Sound
import DhcpEngine.Top.Client.Rfc
import DhcpEngine.Top.Check

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineCheck

namespace DhcpClientCheck

variable {B M E V D W S : Type}

theorem sound_ok : sound sampleConfig 8#usize = ok true := by
  obtain ⟨b, hb, hbi⟩ := DhcpEngineSend.identity_sound_spec sampleConfig
  obtain ⟨b1, hb1, hb1i⟩ := DhcpClientEncode.sends_fit_spec sampleConfig
  obtain ⟨b2, hb2, hb2i⟩ := DhcpEngineSend.fresh_identifiers_spec sampleConfig.transaction_identifiers
  obtain ⟨b3, hb3, hb3i⟩ := DhcpEngineSend.lease_request_sound_spec sampleConfig.requested_lease
  have e0 : b = true := hbi.2 (by simp [sampleConfig])
  have e1 : b1 = true := hb1i.2 (by
    simp [DhcpClientEncode.idOcts, DhcpClientEncode.leaseOcts, DhcpClientEncode.spanOcts,
      sampleConfig])
  have e2 : b2 = true := hb2i.2 (Or.inl rfl)
  have e3 : b3 = true := hb3i.2 (fun n h => by cases h)
  subst e0 e1 e2 e3
  refine (DhcpEffect.sound_true_iff sampleConfig 8#usize).mpr
    { known := fun s h => by simp [sampleConfig] at h
      identity := hb, sends := hb1, maximum_size := by simp [sampleConfig]
      attempts := by simp [sampleConfig], fresh := hb2
      collect := ⟨_, DhcpEngineClient.limit_eq, by simp [sampleConfig]⟩
      lease := hb3, out := by simp }


theorem okOf {α : Type} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) : ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem codes_add_ok (r : Codes) (code : U8) : ∃ r', Codes.add r code = ok r' := by
  have h : Codes.add r code ⦃ fun _ => True ⦄ := by
    unfold Codes.add
    step*
  obtain ⟨v, hv, -⟩ := okOf h
  exact ⟨v, hv⟩

theorem client_default_ok (h : HostContext) (code : U8) : ∃ o, client_default h code = ok o := by
  unfold client_default host_requirement
  split <;> (try split) <;> (try split) <;> simp

theorem empty_len : Slice.len (emptySlice Parameter) = 0#usize :=
  UScalar.eq_of_val_eq (by simp [emptySlice])

theorem fallback_row_empty (code : U8) : fallback_row (emptySlice Parameter) code = ok 0#usize := by
  unfold fallback_row
  rw [empty_len]
  unfold fallback_row_loop
  simp

theorem catalog_len : (Slice.len (Array.to_slice CATALOG)).val = 8 := by simp

theorem catalog_loop_ok (h : HostContext) :
    ∀ k (rows : Codes) (i : Usize), 8 - i.val = k →
      ∃ r, catalog_rows_loop (emptySlice Parameter) h rows i = ok r := by
  intro k
  induction k with
  | zero =>
    intro rows i hk
    unfold catalog_rows_loop
    have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
    have hc : ¬ (i < Slice.len (Array.to_slice CATALOG)) := by
      have := catalog_len; scalar_tac
    rw [hs, bind_ok]
    simp only [hc, ↓reduceIte]
    exact ⟨rows, rfl⟩
  | succ k ih =>
    intro rows i hk
    unfold catalog_rows_loop
    have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
    have hc : i < Slice.len (Array.to_slice CATALOG) := by
      have := catalog_len; scalar_tac
    rw [hs, bind_ok]
    simp only [hc, ↓reduceIte]
    have hidx : Array.index_usize CATALOG i ⦃ fun _ => True ⦄ := by
      step*
    obtain ⟨code, hcode, -⟩ := okOf hidx
    rw [hcode, bind_ok, fallback_row_empty, bind_ok, empty_len]
    obtain ⟨o, ho⟩ := client_default_ok h code
    have hge : (0#usize : Usize) >= 0#usize := by scalar_tac
    simp only [hge, ↓reduceIte, ho, bind_ok]
    have hi1 : (i + 1#usize : Result Usize) ⦃ fun j => j.val = i.val + 1 ⦄ := by
      step*
    obtain ⟨j, hj, hjv⟩ := okOf hi1
    have hk' : 8 - j.val = k := by have := catalog_len; scalar_tac
    cases o with
    | none =>
      simp only [bind_ok, hj]
      exact ih rows j hk'
    | some _ =>
      obtain ⟨rows1, hr1⟩ := codes_add_ok rows code
      simp only [hr1, bind_ok, hj]
      exact ih rows1 j hk'

theorem len_empty (T : Type) : Slice.len (emptySlice T) = 0#usize :=
  UScalar.eq_of_val_eq (by simp [emptySlice])

theorem zz_sub : (0#usize - 0#usize : Result Usize) = ok 0#usize := by
  have h : (0#usize - 0#usize : Result Usize) ⦃ fun j => j.val = 0 ⦄ := by step*
  obtain ⟨j, hj, hjv⟩ := okOf h
  have hj0 : j = 0#usize := UScalar.eq_of_val_eq (by simp [hjv])
  rw [hj, hj0]

theorem fallback_ok : fallback_sound sampleConfig (emptySlice Parameter) = ok true := by
  unfold fallback_sound configuration_codes configuration_codes_loop
  have hs : lift (Array.to_slice CATALOG) = ok (Array.to_slice CATALOG) := rfl
  have hsub : (core.num.Usize.MAX - Slice.len (Array.to_slice CATALOG) : Result Usize)
      ⦃ fun _ => True ⦄ := by
    have := catalog_len
    step*
  obtain ⟨j, hj, -⟩ := okOf hsub
  simp only [hs, bind_ok, hj, len_empty]
  have hj8 : (0#usize : Usize) ≤ j := by scalar_tac
  simp [sampleConfig, HostContext.STANDARD, hj8]

theorem inside_empty : inside (emptySlice U8) emptySpan = ok true := by
  unfold inside
  simp only [len_empty, emptySpan, DhcpBuild.span, zz_sub, bind_ok]
  simp

theorem spans_ok : spans_inside sampleConfig (emptySlice U8) (emptySlice Parameter)
    (emptySlice server.config.Span) = ok true := by
  unfold spans_inside spans_inside_loop0 spans_inside_loop1
  simp only [sampleConfig, DhcpBuild.clientConfig, maybe_inside, inside_empty, bind_ok, len_empty]
  simp

theorem values_ok : values_sound sampleConfig (emptySlice U8) = ok true := by
  unfold values_sound
  simp [sampleConfig]

theorem first_mask_empty : first_mask (emptySlice Parameter) = ok none := by
  unfold first_mask
  rw [fallback_row_empty, bind_ok, len_empty]
  simp

/-- A scratch arena of `dhcp::MAX_MESSAGE` octets (`layout`). -/
def bigScratch : Slice U8 :=
  Slice.from (List.replicate 65507 0#u8) (by rw [List.length_replicate]; scalar_tac)

/-- The arenas `Client::new` accepts with `sampleConfig`: no configuration
octets, defaults or vendor classes, and `bigScratch`. -/
def bigArenas : Arenas Unit (Slice U8) (Slice Parameter) (Slice server.config.Span) (Slice U8) :=
  DhcpBuild.arenas (emptySlice U8) (emptySlice Parameter) (emptySlice server.config.Span)
    bigScratch

theorem big_val : bigScratch.val = List.replicate 65507 0#u8 := Slice.from_val _ _

theorem big_len : Slice.len bigScratch = 65507#usize := by
  apply UScalar.eq_of_val_eq
  rw [Slice.len_val]
  show bigScratch.val.length = _
  rw [big_val, List.length_replicate]
  rfl

theorem layout_ok : layout sampleConfig = ok (DhcpBuild.layout dhcp.MAX_MESSAGE) :=
  DhcpEffect.layout_eq sampleConfig

/-- `Client::new` accepts `sampleConfig` on `bigArenas`. -/
theorem new_ok : ∃ c0 : Client (Slice U8) Unit (Slice U8) (Slice Parameter) (Slice server.config.Span)
    (Slice U8) 4#usize 8#usize,
    Client.new 4#usize 8#usize sliceAsRef sliceClone sampleMemory sampleConfig bigArenas =
      ok (some c0) := by
  obtain ⟨r, hr⟩ := catalog_loop_ok HostContext.STANDARD 8 Codes.NONE 0#usize rfl
  obtain ⟨a, ha, -⟩ := okOf (core.array.from_fn.spec 4#usize
    (Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer 4#usize 8#usize sliceAsRef
      sliceClone sampleMemory) () (fun _ _ => True) (fun _ _ => True) trivial
    (fun _ _ _ _ => by
      simp [Client.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeOptionOffer.call_mut]))
  obtain ⟨q, hq, -⟩ := QueueProofs.new_spec (Output (Slice U8)) 8#usize
  have hmax := DhcpClientEncode.max_message_val
  have hlt : ¬ (Slice.len bigScratch < dhcp.MAX_MESSAGE) := by
    rw [big_len]; scalar_tac
  have hh : sampleConfig.host = HostContext.STANDARD := rfl
  have hrows : catalog_rows (emptySlice Parameter) sampleConfig.host = ok r := by
    rw [hh]; exact hr
  obtain ⟨i3, hi⟩ : ∃ i3, dhcp.Index.new = ok i3 := ⟨_, rfl⟩
  exact ⟨_, (DhcpEffect.new_effect sliceAsRef sliceClone sampleMemory sampleConfig bigArenas
    _).mpr (.made (by decide) sound_ok rfl fallback_ok rfl rfl spans_ok values_ok layout_ok rfl
      hlt hrows (fallback_row_empty 28#u8) first_mask_empty ha hq hi)⟩

/-- Clones of `sliceClone` hold the same octets. -/
theorem clone_law : ∀ b b', core.clone.Clone.clone sliceClone b = ok b' →
    core.convert.AsRef.as_ref sliceAsRef b' = core.convert.AsRef.as_ref sliceAsRef b := by
  intro b b' h
  simp only [sliceClone, Result.ok.injEq] at h
  rw [h]

open DhcpEngineRfc

/-- A `step` that answers every call `Consumed` and changes nothing: it
takes an output that is not there. -/
def mutStep {OFFERS OUT : Usize}
    (_asRef : core.convert.AsRef B (Slice U8)) (_cl : core.clone.Clone B)
    (_inst : Memory M V D W S) (_EInst : Entropy E) (c : Client B M V D W S OFFERS OUT)
    (_entropy : E) (_a : Action B) : Result (Observation B × Client B M V D W S OFFERS OUT) :=
  ok (.Consumed, c)

/-- A drain consumed with no output is no cut of the code's stages: the
statement fails for `mutStep` on the one-call run from `Client::new`. -/
theorem refutes_drain : ¬ (clRunsRfc @mutStep) := by
  intro h
  obtain ⟨c0, hnew⟩ := new_ok
  obtain ⟨-, stages, hst, -⟩ := h sliceAsRef sliceClone sampleMemory zeroEntropy
    (slice_lawful U8) (slice_lawful U8) clone_law sampleConfig bigArenas c0 hnew () 1
    (fun _ => c0) (fun _ => .Drain) (fun _ => .Consumed) rfl
    (fun _ _ => rfl) (fun _ _ => trivial) (fun _ _ m hm => by cases hm)
  rcases hst 0 (by decide) with ⟨hu, -, -⟩ | ⟨c₁, e, rest, ⟨hown, -, -⟩⟩
  · simp at hu
  · obtain ⟨⟨x, hx⟩, -⟩ := hown
    cases hx

/-- The run of no calls from the client `Client::new` makes on
`sampleConfig`: every hypothesis of the statement holds. -/
theorem witness :
    ∃ (B M V D W S E : Type) (OFFERS OUT : Usize)
      (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
      (inst : Memory M V D W S) (EInst : Entropy E)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
        inst.coreconvertAsMutSelf_ScratchSliceU8Inst)
      (_ : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
        inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
      (_ : clCloneLaw asRef cl)
      (config : ClientConfig) (arenas : Arenas M V D W S) (c0 : Client B M V D W S OFFERS OUT)
      (_ : Client.new OFFERS OUT asRef cl inst config arenas = ok (some c0))
      (entropy : E) (n : Nat) (st : Nat → Client B M V D W S OFFERS OUT)
      (act : Nat → Action B) (obs : Nat → Observation B)
      (_ : st 0 = c0)
      (_ : ∀ i < n, Client.step asRef cl inst EInst (st i) entropy (act i) = ok (obs i, st (i + 1)))
      (_ : ∀ i < n, clTimely asRef cl inst (st i) (act i))
      (_ : ∀ i < n, ∀ m, act i = Action.Receive m → clBuilt asRef m), True := by
  obtain ⟨c0, hnew⟩ := new_ok
  exact ⟨Slice U8, Unit, Slice U8, ⟨Slice Parameter, Slice server.config.Span, Slice U8, ⟨Unit,
    4#usize, 8#usize, ⟨sliceAsRef, sliceClone, sampleMemory, ⟨zeroEntropy,
    slice_lawful U8, slice_lawful U8, ⟨clone_law, sampleConfig, bigArenas, ⟨c0, hnew, (), ⟨0,
    fun _ => c0, fun _ => .Drain, ⟨fun _ => .Consumed, rfl,
    fun _ h => absurd h (Nat.not_lt_zero _), ⟨fun _ h => absurd h (Nat.not_lt_zero _),
    fun _ h => absurd h (Nat.not_lt_zero _), trivial⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

end DhcpClientCheck
