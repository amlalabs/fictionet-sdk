import QuicPacketSatisfiable

/-!
# Retry can be met, and binds

A server that wants the client to prove its address (RFC 9000 8.1.2) answers
the client's first Initial with a Retry (17.2.5): its Destination Connection
ID is the client's Source Connection ID, its Source Connection ID is a new
value, it carries a token, and its Retry Integrity Tag (RFC 9001 5.8) is the
crypto specification's AES-128-GCM over the Retry Pseudo-Packet. The proofs
never evaluate AES: they use only that the tag is AES-128-GCM's output for
the empty plaintext, so 16 bytes long.

* `retry_sent`: the server's Retry meets `RetrySendOk`.
* `retry_accepted`: the client, which has seen nothing from the server yet,
  keeps it: `RetryAccepted` (none of the discard rules of
  `MustDiscardHeader` applies), with a well-formed receiver
  (`RecvConnOk`).
* `continuation_ok`: the client's next Initial carries the Retry's token
  and Source Connection ID, its own Source Connection ID, the original
  version and the same ClientHello: `InitialAfterRetryOk`.

And the rules bind:

* `forged_discarded`: the same Retry with one bit of its tag changed must be
  discarded (RFC 9000 17.2.5.2: "Clients MUST discard Retry packets that have
  a Retry Integrity Tag that cannot be validated").
* `second_retry_discarded`: once the client has processed a Retry, another
  must be discarded ("A client MUST accept and process at most one Retry
  packet for each connection attempt").
* `unchanged_initial_fails`: an Initial that ignores the Retry (the old
  Destination Connection ID, no token) breaks `InitialAfterRetryOk`.
-/

namespace QuicSpec.RetrySatisfiable

open QuicSpec QuicSpec.KeySchedule QuicSpec.PacketWire QuicSpec.PacketSatisfiable

/-! ## AES-128-GCM and the tag -/

/-- AES-128-GCM of the crypto specification (NIST SP 800-38D), in the
argument order of `AesGcm128`: key, nonce, associated data, plaintext. -/
def gcm : AesGcm128 := fun k n a p =>
  fromWire (CryptoSpec.gcmSeal CryptoSpec.aes128 (toWire k) (toWire n) (toWire p) (toWire a))

/-- With the empty plaintext the output is the 16-byte tag. -/
theorem length_gcm_empty (k n a : Bytes) : (gcm k n a []).length = 16 := by
  simp only [gcm, length_fromWire]
  rw [(CryptoSpec.gcmSeal_length_recover CryptoSpec.aes128
    (fun k b => CryptoSpec.length_aesCipher k b) _ _ _ _).1]
  simp [toWire]

/-! ## The connection IDs and the Retry -/

/-- The client's first Destination Connection ID (7.2: at least 8 bytes),
its Source Connection ID, and the server's new Source Connection ID. -/
def odcid : Bytes := [1, 2, 3, 4, 5, 6, 7, 8]
def cscid : Bytes := [11, 12, 13, 14, 15, 16, 17, 18]
def rscid : Bytes := [21, 22, 23, 24, 25, 26, 27, 28]

/-- The address validation token (8.1.2). -/
def token : Bytes := [7, 7, 7, 7]

/-- The Retry without its tag (17.2.5). -/
def untagged : Bytes := retryWithoutTag .v1 0 cscid rscid token

theorem length_untagged : untagged.length = 27 := by decide

/-- RFC 9001 5.8: the Retry Integrity Tag over the Retry Pseudo-Packet. -/
def tag : Bytes := gcm (retryKey .v1) (retryNonce .v1) (retryPseudoPacket odcid untagged) []

theorem length_tag : tag.length = 16 := length_gcm_empty _ _ _

def retry : Packet := .retry .v1 0 cscid rscid token tag

def wire : Bytes := untagged ++ tag

theorem length_wire : wire.length = 43 := by
  simp [wire, length_untagged, length_tag]

theorem image (cidLen : Nat) : PacketImage cidLen retry wire 0 :=
  ⟨by decide, by decide, by decide, length_tag, rfl, rfl⟩

theorem tag_valid : RetryTagValid gcm .v1 odcid wire := by
  refine ⟨by rw [length_wire]; decide, ?_⟩
  rw [length_wire, show 43 - 16 = untagged.length by rw [length_untagged]]
  simp only [wire, List.drop_left, List.take_left]
  rfl

/-- RFC 9000 17.2.5.1, RFC 9001 5.8, RFC 9369 4.1: the server's Retry. -/
theorem retry_sent : RetrySendOk gcm .v1 odcid cscid retry wire :=
  ⟨rfl, rfl, by decide, image 0, tag_valid⟩

/-! ## The client keeps it -/

/-- The client after sending its first Initial: nothing from the server
processed yet, only Initial keys. -/
def clientConn (saw : Prop) : RecvConn where
  role := .client
  cidLen := 8
  originalVersion := .v1
  negotiatedVersion := .v1
  originalDcid := odcid
  retryScid := none
  sawServerInitialOrRetry := saw
  datagramLen := 1200
  expected := fun _ => 0
  processed := fun _ _ => False
  dropBelow := fun _ => 0
  initialAbandoned := False
  helloBeforeRetry := none
  curGen := 0
  pnGen := fun _ => none
  peerUpdateUnacked := False
  firstInDatagram := True
  datagramProcessed := False
  datagramTail := wire.drop (wire.length - 16)
  resetTokens := []
  peerScid := none
  pnsBeforeRetry := fun _ _ => False
  authFailures := 0
  smallRecv := false
  keysHeld := fun pt v g => pt = .initial ∧ v = .v1 ∧ g = 0
  oneRttKeysReady := False
  peerHandshakeConfirmed := False
  acknowledgedCurrentKeyPhase := False
  peerMayUpdate := False
  nextKeysDeferred := False
  localCids := [cscid]
  activeIssuedCids := [cscid]
  issuedCidSeqs := [(0, cscid)]
  addrMatches := False

theorem clientConn_ok (saw : Prop) : RecvConnOk (clientConn saw) := by
  refine ⟨by simp [clientConn], fun sp => by simp [clientConn, pnMax], fun sp => by simp [clientConn],
    fun ⟨_, h⟩ => by simp [clientConn] at h, by simp [clientConn], fun h => h.elim, fun c m => m,
    fun c m => ⟨0, by simpa [clientConn] using m⟩, fun n d m h h' => ?_,
    fun h => h.elim, fun h => by simp [clientConn] at h⟩
  simp only [clientConn, List.mem_singleton, Prod.mk.injEq] at h h'
  rw [h.1, h'.1]

/-! ### Reading the header of `untagged ++ t` for any tag `t` -/

theorem byte0_wire (t : Bytes) : byte0 (untagged ++ t) = 0xF0 := by
  simp [byte0, untagged, retryWithoutTag, LongType.bits]

theorem longVersion_wire (t : Bytes) : longVersion (untagged ++ t) = 1 := by
  unfold longVersion
  rw [List.drop_append_of_le_length (by rw [length_untagged]; omega),
    List.take_append_of_le_length (by simp [length_untagged])]
  decide

theorem getD5_wire (t : Bytes) : (untagged ++ t).getD 5 0 = 8 := by
  simp [untagged, retryWithoutTag]
  decide

theorem long_wire (t : Bytes) : IsLong (untagged ++ t) := by
  unfold IsLong
  rw [byte0_wire]

theorem fixed_wire (t : Bytes) : FixedBit (untagged ++ t) := by
  unfold FixedBit
  rw [byte0_wire]

theorem type_wire (t : Bytes) : longTypeOf? (untagged ++ t) = some (.v1, .retry) := by
  simp only [longTypeOf?, byte0_wire, longVersion_wire]
  decide

/-- The Version and connection IDs of `untagged ++ t` are those of the
Retry. -/
theorem shape_wire (t : Bytes) :
    untagged ++ t = longBytes 0xF0 1 cscid rscid (token ++ t) := by
  simp [untagged, retryWithoutTag, longBytes, LongType.bits, Version.wire]

theorem prefix_wire (t : Bytes) : LongPrefix (untagged ++ t) 1 cscid rscid (token ++ t) := by
  refine ⟨UInt8.ofNat 0xF0, ?_, by decide, by decide, by decide⟩
  rw [shape_wire]
  simp [longBytes]

theorem prefix_unique {t d s rest : Bytes} {ver : Nat}
    (h : LongPrefix (untagged ++ t) ver d s rest) : d = cscid ∧ s = rscid := by
  obtain ⟨b0, hb, hd, hs, hv⟩ := h
  rw [shape_wire] at hb
  have e : longBytes 0xF0 1 cscid rscid (token ++ t) = longBytes b0.toNat ver d s rest := by
    rw [hb]
    simp [longBytes]
  obtain ⟨-, -, rfl, rfl, -⟩ := longBytes_inj (by decide) b0.toNat_lt (by decide) hv (by decide)
    (by decide) (by omega) (by omega) e
  exact ⟨rfl, rfl⟩

theorem dcid_matches (saw : Prop) (t : Bytes) : DcidMatches (clientConn saw) (untagged ++ t) :=
  ⟨cscid, .inl ⟨long_wire t, rscid, token ++ t, by rw [longVersion_wire]; exact prefix_wire t⟩,
    .inl ⟨by decide, by simp [clientConn]⟩⟩

/-- The discard rules of `MustDiscardHeader` that read only the header: none
applies to `untagged ++ t`, for any tag. The Retry rule (the last) is left. -/
theorem header_rules (saw : Prop) (t : Bytes)
    (h : MustDiscardHeader (clientConn saw) gcm (untagged ++ t)) :
    ∃ v d s tok tg u, PacketImage 8 (.retry v u d s tok tg) (untagged ++ t) 0 ∧
      (s = odcid ∨ saw ∨ ¬ RetryTagValid gcm v odcid (untagged ++ t) ∨ tok = [] ∨ v ≠ .v1) := by
  rcases h with nd | ⟨nf, -⟩ | ⟨-, -, big | ⟨d, s, rest, pre, big⟩⟩ | ⟨v, hv, -⟩ | ⟨v, hv, -⟩ |
    ⟨v, hv, -⟩ | ⟨-, v, hv⟩ | ⟨ab, -⟩ | ⟨role, -⟩ | ⟨-, s, hs, -⟩ | ⟨s, hs, -⟩ | ⟨small, -⟩ | ⟨-, r⟩
  · exact absurd (dcid_matches saw t) nd
  · exact absurd (fixed_wire t) nf
  · rw [getD5_wire] at big
    exact absurd big (by decide)
  · obtain ⟨-, rfl⟩ := prefix_unique pre
    exact absurd big (by decide)
  all_goals first
    | (rw [type_wire] at hv; cases hv)
    | (simp [clientConn] at ab)
    | (simp [clientConn] at role)
    | (simp [clientConn] at hs)
    | (simp [clientConn] at small)
    | exact r

/-- RFC 9000 17.2.5.2: the client keeps the server's Retry. -/
theorem retry_accepted : RetryAccepted (clientConn False) gcm wire retry := by
  refine ⟨rfl, fun h => ?_, ⟨_, _, _, _, _, _, rfl⟩, image 8⟩
  obtain ⟨v, d, s, tok, tg, u, img, bad⟩ := header_rules False tag h
  obtain ⟨e, -⟩ := packetImage_unique (image 8) img
  simp only [retry, Packet.retry.injEq] at e
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := e
  rcases bad with h | h | h | h | h
  · exact absurd h (by decide)
  · exact h
  · exact h tag_valid
  · exact absurd h (by decide)
  · exact h rfl

/-! ## The client's next Initial -/

/-- The ClientHello the client's first Initial carried. -/
def hello : Bytes := [1, 0, 0, 4, 3, 3, 0, 0]

/-- RFC 9000 17.2.5.2, 17.2.5.3: the client's next Initial goes to the
Retry's Source Connection ID with the Retry's token, from its own Source
Connection ID, in the original version, with the same ClientHello. -/
def nextInitial : Packet := .initial .v1 0 rscid cscid token 1 0 (List.replicate 1100 0)

theorem continuation_ok : InitialAfterRetryOk .v1 cscid hello retry nextInitial [.crypto 0 hello] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  intro off d m i _ _
  simp only [List.mem_singleton, Frame.crypto.injEq] at m
  obtain ⟨rfl, rfl⟩ := m
  simp

/-! ## The rules bind -/

/-- The tag with one bit flipped. -/
def forgedTag : Bytes := (tag.headD 0 ^^^ 1) :: tag.tail

theorem forged_ne : forgedTag ≠ tag := by
  intro h
  have hl := length_tag
  cases ht : tag with
  | nil => rw [ht] at hl; cases hl
  | cons b rest =>
    rw [forgedTag, ht] at h
    simp only [List.headD_cons, List.tail_cons, List.cons.injEq] at h
    have h2 := congrArg (fun x : UInt8 => x.toNat.testBit 0) h.1
    simp only [UInt8.toNat_xor, Nat.testBit_xor] at h2
    revert h2
    cases b.toNat.testBit 0 <;> decide

theorem length_forged : forgedTag.length = 16 := by
  have := length_tag
  cases ht : tag with
  | nil => rw [ht] at this; cases this
  | cons b rest => rw [ht] at this; simpa [forgedTag, ht] using this

/-- RFC 9000 17.2.5.2: "Clients MUST discard Retry packets that have a Retry
Integrity Tag that cannot be validated": the Retry with a forged tag must be
discarded, and is not kept. -/
theorem forged_discarded :
    MustDiscardHeader (clientConn False) gcm (untagged ++ forgedTag) ∧
      ¬ RetryAccepted (clientConn False) gcm (untagged ++ forgedTag)
        (.retry .v1 0 cscid rscid token forgedTag) := by
  have must : MustDiscardHeader (clientConn False) gcm (untagged ++ forgedTag) := by
    refine .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))))))))))
    refine ⟨.v1, cscid, rscid, token, forgedTag, 0,
      ⟨by decide, by decide, by decide, length_forged, rfl, rfl⟩, .inr (.inr (.inl ?_))⟩
    rintro ⟨-, h⟩
    have hl : (untagged ++ forgedTag).length - 16 = untagged.length := by
      simp [length_forged]
    rw [hl] at h
    simp only [List.drop_left, List.take_left] at h
    exact forged_ne h
  exact ⟨must, fun ⟨_, keep, _⟩ => keep must⟩

/-- RFC 9000 17.2.5.2: "A client MUST accept and process at most one Retry
packet for each connection attempt. After the client has received and
processed an Initial or Retry packet from the server, it MUST discard any
subsequent Retry packets that it receives": the same Retry, arriving after
one was processed, must be discarded. -/
theorem second_retry_discarded : MustDiscardHeader (clientConn True) gcm wire :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,
    .v1, cscid, rscid, token, tag, 0, image 8, .inr (.inl trivial)⟩)))))))))))

/-- RFC 9000 17.2.5.2, 17.2.5.3: an Initial that ignores the Retry, sent to
the client's first Destination Connection ID without the token, breaks the
rule. -/
theorem unchanged_initial_fails :
    ¬ InitialAfterRetryOk .v1 cscid hello retry
      (.initial .v1 0 odcid cscid [] 1 0 (List.replicate 1100 0)) [.crypto 0 hello] := by
  rintro ⟨h, -⟩
  exact absurd h (by decide)

#print axioms retry_sent
#print axioms retry_accepted
#print axioms continuation_ok
#print axioms forged_discarded
#print axioms second_retry_discarded
#print axioms unchanged_initial_fails

end QuicSpec.RetrySatisfiable
