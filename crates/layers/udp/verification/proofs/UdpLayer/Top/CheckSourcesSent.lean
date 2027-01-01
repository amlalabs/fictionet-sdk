import UdpLayer.Effect.CheckSource
import UdpLayer.Lemmas.QueueChecked
import UdpLayer.Top.CheckSources

/-! # What `Udp::check_sources` leaves of the datagrams that wait

Each socket keeps all but what the check writes: whether the host has its source, and the source of each datagram it has
to send (`SourcesChecked`). -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- What a send queue has on a datagram, but for whether the host has its source. -/
def uncheckedSource (datagram : Meta) : Meta :=
  match datagram.entry with
  | .Outbound port _ tos hop_limit df_mode options =>
    { datagram with entry := .Outbound port .Unchecked tos hop_limit df_mode options }
  | .Datagram .. => datagram

/-- `new` is `old` with its sources checked again: every place of its send queue has what it had, but for that check. -/
structure SourcesChecked (old new : Socket M P) : Prop where
  kept : new = { old with checked4 := new.checked4, checked6 := new.checked6, tx := { old.tx with «meta» := new.tx.meta } }
  places : ∀ {was : Slice Meta}, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref old.tx.meta = ok was →
    ∃ is : Slice Meta, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref new.tx.meta = ok is ∧
      is.val.map uncheckedSource = was.val.map uncheckedSource

variable {mem}

theorem SourcesChecked.refl (sock : Socket M P) : SourcesChecked mem sock sock := ⟨rfl, fun read => ⟨_, read, rfl⟩⟩

theorem SourcesChecked.trans {a b c : Socket M P} (first : SourcesChecked mem a b) (second : SourcesChecked mem b c) :
    SourcesChecked mem a c where
  kept := by rw [second.kept, first.kept]
  places read :=
    have ⟨_, read, one⟩ := first.places read
    have ⟨_, read, two⟩ := second.places read
    ⟨_, read, two.trans one⟩

private theorem unchecked_same {m m' : Meta} (only_ : OnlyCheck m m') : uncheckedSource m' = uncheckedSource m := by
  cases only_ with
  | kept => rfl
  | sent is => simp only [uncheckedSource, is]

/-- **`check_sources` leaves each socket with every datagram that waits, in its place and as it was sent.** -/
theorem check_sources_sent (metas : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst)
    (rows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {s s' : Udp X M P R AD}
    (run : Udp.check_sources mem s = ok s') : EachRow mem (SourcesChecked mem) s.rows s'.rows := by
  obtain ⟨_, _, rfl, each⟩ := check_sources_each rows (E := SourcesChecked mem) .refl .trans (fun check => by
    obtain ⟨_, _, _, checks, rfl⟩ := socket_check_source_writes check
    refine ⟨by rw [check_sources_rest _ _ _ _ _ checks], fun {was} read => ?_⟩
    obtain ⟨is, read, length, each⟩ := check_sources_places _ _ _ _ _ metas read checks
    refine ⟨is, read, List.ext_getElem? fun i => ?_⟩
    rw [List.getElem?_map, List.getElem?_map]
    cases there : was.val[i]? with
    | none => rw [List.getElem?_eq_none (length.trans_le (List.getElem?_eq_none_iff.mp there))]
    | some m =>
      obtain ⟨_, here, only_⟩ := each i m there
      rw [here]
      exact congrArg some (unchecked_same only_)) run
  exact each

end UdpLayerTop
