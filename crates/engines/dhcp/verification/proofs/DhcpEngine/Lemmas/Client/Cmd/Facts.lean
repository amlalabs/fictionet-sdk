import DhcpEngine.Lemmas.Client.Cmd.Code
import DhcpEngine.Effect.Client.OutputRoom

/-! # Facts the probe and command stages share

`room_of_ok` (`Client.output_room`), `quiet_of_timer_none` (no timer is
due), `settles_of_quiet`, `valsOf_of`, `wordAt_of`, `ofU32_succ`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)
open DhcpAddress (num)

namespace DhcpClientView

section Facts

variable {B M O Q V W S E : Type} {OUT : Nat}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- `Client.output_room` answered true: the queue has room for six more. -/
theorem room_of_ok (c : Client B M O Q V W S) (xs : List (Output B))
    (hq : Queued inst OUT c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT := by
  exact DhcpEffect.output_room_room asRef cl inst hq h

/-- A client with no timer due is quiet, and so settles. -/
theorem quiet_of_timer_none (entropy : E) (c : Client B M O Q V W S)
    (h : Client.timer asRef cl inst c = ok none) : Quiet asRef cl inst EInst entropy c :=
  DhcpEngineClient.fire_none asRef cl inst EInst c entropy h

/-- A quiet client settles within any number of rounds. -/
theorem settles_of_quiet (entropy : E) (c : Client B M O Q V W S)
    (h : Quiet asRef cl inst EInst entropy c) : ∀ k, Settles asRef cl inst EInst entropy k c
  | 0 => h
  | _ + 1 => Or.inl h

/-- The values arena read through `valsOf`. -/
theorem valsOf_of (c : Client B M O Q V W S) (vals : Slice U8)
    (h : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.values = ok vals) :
    valsOf inst c = vals := by
  unfold valsOf
  rw [h]
  rfl

/-- The entropy word at an index read through `wordAt`. -/
theorem wordAt_of (entropy : E) (i : U64) (w : U32) (h : EInst.word entropy i = ok w) :
    wordAt EInst entropy i = ofU32 w := by
  unfold wordAt
  rw [h]
  rfl

/-- The next sequential 'xid' in the spec's arithmetic. -/
theorem ofU32_succ (a : U32) : ofU32 (U32.wrapping_add a 1#u32) = ofU32 a + 1 := by
  apply UInt32.toNat_inj.1
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat', U32.wrapping_add_val_eq]
  have ha : a.val < 2 ^ 32 := by scalar_tac
  have h1 : (1#u32).val = 1 := rfl
  rw [h1]
  simp only [UInt32.toNat_one]
  have hs : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def]; rfl
  rw [hs]
  omega

end Facts


/-- The spec message of a send queued with another 'xid'. -/
theorem sendToMessage_xid (cfg : ClientConfig) (vals : List U8) (send : Send) (x : U32) :
    DhcpEngineSend.sendToMessage cfg vals { send with xid := x } =
      { DhcpEngineSend.sendToMessage cfg vals send with xid := ofU32 x } := rfl

/-- The addressing of a send does not read its 'xid'. -/
theorem sendToDest_xid (send : Send) (x : U32) :
    DhcpEngineSend.sendToDest { send with xid := x } = DhcpEngineSend.sendToDest send := rfl

/-- The 'client identifier' option of every send is the configured one. -/
theorem sendToMessage_opts61 (cfg : ClientConfig) (vals : List U8) (send : Send) :
    (DhcpEngineSend.sendToMessage cfg vals send).opts 61 =
      (DhcpEngineSend.clientIdOf cfg vals).map ofBytes := rfl

/-- Outputs none of which is a send hold no send. -/
theorem sends_none {B : Type} (new : List (Output B)) (h : ∀ o ∈ new, ∀ s, o ≠ .Send s) :
    (new.filterMap fun o => match o with
      | .Send s => some s
      | _ => none) = [] := by
  induction new with
  | nil => rfl
  | cons o new ih =>
    rw [List.filterMap_cons]
    cases o with
    | Send s => exact absurd rfl (h _ List.mem_cons_self s)
    | _ => exact ih (fun o' ho' => h o' (List.mem_cons_of_mem _ ho'))


/-- A `U64` read back from its value. -/
theorem u64_of_val (i : U64) : (⟨BitVec.ofNat 64 i.val⟩ : U64) = i := by
  apply UScalar.eq_of_val_eq
  show (BitVec.ofNat 64 i.val).toNat = i.val
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- The limited broadcast address is no host address. -/
theorem broadcast_not_host : Dhcp.hostAddress (ofU32 (num DhcpAddress.broadcast)) = false := by
  have h : ofU32 (num DhcpAddress.broadcast) = Dhcp.limitedBroadcast :=
    DhcpEngineSend.ipOf_broadcast
  rw [h]
  decide


end DhcpClientView
