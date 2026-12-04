import DhcpEngine.Lemmas.Client.Cmd.Code

/-! # Facts the probe and command stages share

* `SendsOk`: the octets of every send the client builds conform
  (`DhcpClientEncode.message_conforms`, read for `bytesOf`).
* small specs: `sound_known` (a configured known server is a host
  address), `room_of_ok` (`Client.output_room`), `timer_none_of` (no timer
  is due), `quiet_settles`, `valsOf_of`, `wordAt_of`, `ofU32_succ`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientView

section Facts

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The octets of every send the client builds conform, as the encoder's
`message_conforms` says (with the 'xid' `emit_selected` may give it). -/
def SendsOk (config : ClientConfig) (vals : Slice U8) : Prop :=
  ∀ (c : Client B M V D W S OFFERS OUT) (kind : Kind) (send : Send) (x : Option U32),
    c.config = config → Client.message asRef cl inst c kind = ok send →
    let s := match x with
      | none => send
      | some x => { send with xid := x }
    Dhcp.Conforms (bytesOf config vals s) (DhcpEngineSend.sendToMessage config vals.val s) ∧
      Dhcp.DatagramSizeOk (bytesOf config vals s) (DhcpEngineSend.sendToDest s)

/-- A configured known server is a host address (`sound`, RFC 2131 §4.4.4). -/
theorem sound_known (config : ClientConfig) (out : Usize) (h : sound config out = ok true) :
    ∀ a, config.known_server = some a → Dhcp.hostAddress (ofU32 a) = true := by
  intro a ha
  unfold sound at h
  rw [ha] at h
  obtain ⟨⟨o, known⟩, hm, h⟩ := bind_eq_ok _ _ _ h
  dsimp only at hm h
  rw [DhcpEngineValues.host_address_spec, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hm
  obtain ⟨-, rfl⟩ := hm
  obtain ⟨b, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b1, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b2, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨i, -, h⟩ := bind_eq_ok _ _ _ h
  obtain ⟨b3, -, h⟩ := bind_eq_ok _ _ _ h
  simp only [Result.ok.injEq, Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.2

/-- `Client.output_room` answered true: the queue has room for six more. -/
theorem room_of_ok (c : Client B M V D W S OFFERS OUT) (xs : List (Output B))
    (hq : QueueProofs.Holds c.outputs xs) (h : Client.output_room asRef cl inst c = ok true) :
    xs.length + 6 ≤ OUT.val := by
  unfold Client.output_room at h
  by_cases hge : OUT ≥ 6#usize
  · have hge' : 6 ≤ OUT.val := by
      have := (UScalar.le_equiv _ _).1 hge
      simpa using this
    simp only [hge, ↓reduceIte] at h
    obtain ⟨n, hn, hnv⟩ := QueueProofs.len_spec c.outputs xs hq
    rw [hn, bind_ok] at h
    obtain ⟨r, hr, hrv⟩ :=
      Library.ok_of_spec (Usize.sub_spec (x := OUT) (y := 6#usize) (by scalar_tac))
    rw [hr, bind_ok, Result.ok.injEq, decide_eq_true_eq] at h
    have hle := (UScalar.le_equiv _ _).1 h
    have h6 : (6#usize).val = 6 := rfl
    omega
  · simp only [hge, ↓reduceIte, Result.ok.injEq] at h
    cases h

/-- No timer is due for a client with no lease, no lease under check, not
collecting offers, whose retransmission moment (if any) is ahead. -/
theorem timer_none_of (c : Client B M V D W S OFFERS OUT)
    (hl : c.lease = none) (hc : c.candidate = none) (hp : c.phase ≠ .Selecting)
    (hn : ∀ t, c.next_at = some t → c.now.val < t.val) :
    Client.timer asRef cl inst c = ok none := by
  have hr : reached c.now c.next_at = ok false := by
    rw [DhcpEngineClient.reached_spec]
    cases h : c.next_at with
    | none => rfl
    | some t =>
      have := hn t h
      have hnle : ¬ (t ≤ c.now) := fun h' => by
        have := (UScalar.le_equiv _ _).1 h'; omega
      simp [hnle]
  unfold Client.timer Client.timer_after_expiry
  simp only [hl, hc, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  cases hph : c.phase <;> simp_all

/-- A client with no timer due is quiet, and so settles. -/
theorem quiet_of_timer_none (entropy : E) (c : Client B M V D W S OFFERS OUT)
    (h : Client.timer asRef cl inst c = ok none) : Quiet asRef cl inst EInst entropy c :=
  DhcpEngineClient.fire_none asRef cl inst EInst c entropy h

/-- A quiet client settles within any number of rounds. -/
theorem settles_of_quiet (entropy : E) (c : Client B M V D W S OFFERS OUT)
    (h : Quiet asRef cl inst EInst entropy c) : ∀ k, Settles asRef cl inst EInst entropy k c
  | 0 => h
  | _ + 1 => Or.inl h

/-- The values arena read through `valsOf`. -/
theorem valsOf_of (c : Client B M V D W S OFFERS OUT) (vals : Slice U8)
    (h : inst.coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref c.arenas.values = ok vals) :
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
theorem broadcast_not_host : Dhcp.hostAddress (ofU32 BROADCAST) = false := by
  have h : ofU32 BROADCAST = Dhcp.limitedBroadcast :=
    (DhcpEngineSend.u32Of_eq_limitedBroadcast BROADCAST).2 rfl
  rw [h]
  decide


end DhcpClientView
