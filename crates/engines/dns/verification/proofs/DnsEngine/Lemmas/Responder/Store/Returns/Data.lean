import DnsEngine.Effect.Names.NameBytes
import DnsEngine.Lemmas.Responder.Store.Returns.Copy
import DnsEngine.Lemmas.Responder.Store.Returns.Names

/-! # Writing the data of a record returns

`write_data` and `write_soa` write to the front of the stage. What they wrote is inside it, and the stage keeps its length. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsStoreReturns

@[step]
theorem wire_returns (owner : names.Name) : names.Name.impl.wire owner ⦃ fun octets => octets.length ≤ 255 ∧ Roomy octets ⦄ := by
  have few : (DnsEffect.Names.nameBytes owner).length ≤ 255 := by
    simp only [Slice.length, DnsEffect.Names.nameBytes_val, List.length_take]
    scalar_tac
  simp only [DnsEffect.Names.name_bytes_eq, WP.spec_ok]
  exact ⟨few, by unfold Roomy; scalar_tac⟩

@[step]
theorem put_returns (out : Slice U8) (start : Usize) (x : Slice U8) :
    responder.data.put out start x ⦃ stop written => written.length = out.length ∧
      ∀ last, stop = .Ok last → last.val ≤ out.length ⦄ := by
  unfold responder.data.put
  step*

@[step]
theorem write_texts_loop_returns (texts : Slice (Slice U8)) (out : Slice U8) (start i : Usize) (inside : start.val ≤ out.length) :
    responder.data.write_texts_loop (core.convert.AsRefShared (Slice.Insts.CoreConvertAsRefSlice U8)) texts out start i
      ⦃ stop written => written.length = out.length ∧
      ∀ last, stop = .Ok last → last.val ≤ out.length ⦄ := by
  rw [responder.data.write_texts_loop]
  step*
  all_goals grind
termination_by texts.length - i.val
decreasing_by all_goals scalar_decr_tac

@[step]
theorem write_data_returns (data : records.Data) (out : Slice U8) :
    responder.data.write_data data out ⦃ stop written => written.length = out.length ∧
      ∀ last, stop = .Ok last → last.val ≤ out.length ⦄ := by
  unfold responder.data.write_data core.net.ip_addr.Ipv4Addr.impl.octets core.net.ip_addr.Ipv6Addr.impl.octets
  cases data <;> step*

@[step]
theorem write_soa_returns (soa : records.Soa) (out : Slice U8) :
    responder.data.write_soa soa out ⦃ stop written => written.length = out.length ∧
      ∀ last, stop = .Ok last → last.val ≤ out.length ⦄ := by
  unfold responder.data.write_soa
  step*
