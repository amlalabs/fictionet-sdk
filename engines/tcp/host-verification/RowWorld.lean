import HostIndexProofs
import TcpEngineRefines.Rel

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

section

variable {B W : Type} (world : host.World W B)

/-- The keyed clock calculation shared by the connection worlds. -/
theorem keyed_iss_spec (services : host.Keyed W) (now : U64) :
    ∃ iss, host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world services now =
      ok (iss, services) ∧ iss.val = (now.val * 250 + services.offset.val) % 2 ^ 32 := by
  refine ⟨core.num.U32.wrapping_add
    (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) services.offset, ?_, ?_⟩
  · simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss, lift, bind_ok]
  rw [EndpointsProofs.wrapping_add_u32, UScalar.cast_val_eq,
    core.num.U64.wrapping_mul_val_eq]
  simp only [UScalarTy.numBits, UScalar.size_UScalarTyU64, U64.size_eq]
  change ((now.val * 250) % (2 ^ 64) % (2 ^ 32) + services.offset.val) % (2 ^ 32) = _
  have divides : 2 ^ 32 ∣ 2 ^ 64 := by norm_num
  rw [Nat.mod_mod_of_dvd _ divides, Nat.mod_add_mod]

end

/-- What the host's environment gives its connections: the buffer type's
views and the host world's buffers and option octets, with the laws the
connection proofs use (`TcpEngineRefines.World` without its pair and ISS
source, which each row supplies). `Good` is what the world keeps true of
its own state. -/
structure Env (B Wt : Type) where
  asRef : core.convert.AsRef B (Slice U8)
  asMut : core.convert.AsMut B (Slice U8)
  clone : core.clone.Clone B
  world : host.World Wt B
  view : B → Slice U8
  viewed : OctetsProofs.BufferView asRef view
  cloned : ∀ b, ∃ b', clone.clone b = ok b' ∧ view b' = view b
  Writable : B → Prop
  writeView : ∀ b, Writable b → ∃ back : Slice U8 → B,
    asMut.as_mut b = ok (view b, back) ∧
    ∀ x : Slice U8, x.val.length = (view b).val.length → view (back x) = x ∧ Writable (back x)
  Good : Wt → Prop
  buffer : ∀ (w : Wt) (len : Usize), Good w → ∃ b w', world.buffer w len = ok (b, w') ∧
    (view b).val.length = len.val ∧ Writable b ∧ Good w'
  optionOctets : Option (List Nat) → Nat
  options : ∀ (w : Wt) r, Good w → ∃ n, world.option_octets w r = ok n ∧
    n.val = optionOctets (r.map TcpEngineRefines.route)

/-- RFC 9293 section 3.4.1: the services a row was opened with draw the ISS
of `source` for its pair: the four-microsecond clock plus the keyed offset. -/
theorem keyed_iss {B Wt : Type} (world : host.World Wt B) (source : TcpSpec.IssSource)
    (pair : TcpSpec.SocketPair) (st : host.Keyed Wt)
    (offset : st.offset.val = source.keyed source.key pair.key) (now : U64) :
    host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world st now =
        ok (core.num.U32.wrapping_add (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64))
          st.offset, st) ∧
      TcpEngineRefines.seq (core.num.U32.wrapping_add
          (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) st.offset) =
        TcpSpec.wireSeq ((source.forPair pair).at now.val) := by
  obtain ⟨iss, call, val⟩ := keyed_iss_spec world st now
  have same : iss = core.num.U32.wrapping_add
      (UScalar.cast .U32 (core.num.U64.wrapping_mul now 250#u64)) st.offset := by
    have := call.symm
    simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss, lift, bind_ok,
      ok.injEq, Prod.mk.injEq] at this
    exact this.1
  subst same
  refine ⟨call, ?_⟩
  unfold TcpEngineRefines.seq TcpSpec.wireSeq TcpSpec.IssSource.at TcpSpec.IssSource.forPair
    TcpSpec.modulus SerialArithmetic.modulus SerialArithmetic.tcpBits
  rw [val, ← offset]
  congr 1

/-- The world of the connection on `pair`: the host's environment, the
pair, and the host's ISS source. Its services values are the ones whose
offset is the source's keyed function of the pair, over a good world. -/
def rowWorld {B Wt : Type} (E : Env B Wt) (source : TcpSpec.IssSource)
    (pair : TcpSpec.SocketPair) : TcpEngineRefines.World B (host.Keyed Wt) where
  asRef := E.asRef
  asMut := E.asMut
  clone := E.clone
  services := host.Keyed.Insts.Fictionet_engine_tcpTypesServices E.world
  view := E.view
  viewed := E.viewed
  cloned := E.cloned
  Writable := E.Writable
  writeView := E.writeView
  pair := pair
  source := source
  Serves st := E.Good st.world ∧ st.offset.val = source.keyed source.key pair.key
  iss st now serves := by
    obtain ⟨call, eq⟩ := keyed_iss E.world source pair st serves.2 now
    exact ⟨_, st, call, eq, serves⟩
  buffer st len serves := by
    obtain ⟨b, w', call, len', writable, good⟩ := E.buffer st.world len serves.1
    exact ⟨b, { st with world := w' }, by
      simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.buffer, call, bind_ok]; rfl,
      len', writable, good, serves.2⟩
  optionOctets := E.optionOctets
  options st r serves := by
    obtain ⟨n, call, eq⟩ := E.options st.world r serves.1
    exact ⟨n, by simp only [host.Keyed.Insts.Fictionet_engine_tcpTypesServices.option_octets,
      call], eq⟩

#print axioms keyed_iss_spec
#print axioms keyed_iss

end TcpHostProofs
