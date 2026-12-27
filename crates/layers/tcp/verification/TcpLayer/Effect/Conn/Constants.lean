module

public import FictionetLayerTcp
public import TcpLayer.Effect.Seq.Constants
import all FictionetLayerTcp.Groups.conn_COLD_DEFERRED
import all FictionetLayerTcp.Groups.conn_COLD_IW
import all FictionetLayerTcp.Groups.conn_COLD_LIMITED
import all FictionetLayerTcp.Groups.conn_COLD_RX
import all FictionetLayerTcp.Groups.conn_COLD_TX
import all FictionetLayerTcp.Groups.conn_DEFAULT_CHALLENGE_INTERVAL_MS
import all FictionetLayerTcp.Groups.conn_DEFAULT_CHALLENGE_LIMIT
import all FictionetLayerTcp.Groups.conn_DEFAULT_MSS_V4
import all FictionetLayerTcp.Groups.conn_DEFAULT_MSS_V6
import all FictionetLayerTcp.Groups.conn_DEFAULT_R2_MS
import all FictionetLayerTcp.Groups.conn_INVALID_RATELIMIT_MS
import all FictionetLayerTcp.Groups.conn_MIN_R2_SYN_MS
import all FictionetLayerTcp.Groups.conn_MSL_MS
import all FictionetLayerTcp.Groups.conn_MSS_V4
import all FictionetLayerTcp.Groups.conn_MSS_V6
import all FictionetLayerTcp.Groups.conn_R1_RETRANSMISSIONS
import all FictionetLayerTcp.Groups.conn_TCP_FIN_TIMEOUT_MS
import all FictionetLayerTcp.Groups.conn_TCP_KEEPALIVE_INTVL_MS
import all FictionetLayerTcp.Groups.conn_TCP_KEEPALIVE_PROBES

@[expose] public section

/-! # The constants of `conn.rs`: the cold-state mask bits, the MSS defaults and the retransmission limits

Each constant has two lemmas: `C_eq` states its value as the translation
writes it, and `C_val` its value as a number. These are the only proofs that
unfold the constants; a change to a value in the Rust code changes this file
and the proofs that use the number.
-/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem conn.COLD_TX_eq : conn.COLD_TX = 1#u8 := by unfold conn.COLD_TX; rfl

theorem conn.COLD_TX_val : conn.COLD_TX.val = 1 := by rw [conn.COLD_TX_eq]; rfl

theorem conn.COLD_RX_eq : conn.COLD_RX = 2#u8 := by unfold conn.COLD_RX; rfl

theorem conn.COLD_RX_val : conn.COLD_RX.val = 2 := by rw [conn.COLD_RX_eq]; rfl

theorem conn.COLD_DEFERRED_eq : conn.COLD_DEFERRED = 4#u8 := by unfold conn.COLD_DEFERRED; rfl

theorem conn.COLD_DEFERRED_val : conn.COLD_DEFERRED.val = 4 := by rw [conn.COLD_DEFERRED_eq]; rfl

theorem conn.COLD_IW_eq : conn.COLD_IW = 8#u8 := by unfold conn.COLD_IW; rfl

theorem conn.COLD_IW_val : conn.COLD_IW.val = 8 := by rw [conn.COLD_IW_eq]; rfl

theorem conn.COLD_LIMITED_eq : conn.COLD_LIMITED = 16#u8 := by unfold conn.COLD_LIMITED; rfl

theorem conn.COLD_LIMITED_val : conn.COLD_LIMITED.val = 16 := by rw [conn.COLD_LIMITED_eq]; rfl

theorem conn.MSS_V4_eq : conn.MSS_V4 = 1460#u64 := by unfold conn.MSS_V4; rfl

theorem conn.MSS_V4_val : conn.MSS_V4.val = 1460 := by rw [conn.MSS_V4_eq]; rfl

theorem conn.MSS_V6_eq : conn.MSS_V6 = 1220#u64 := by unfold conn.MSS_V6; rfl

theorem conn.MSS_V6_val : conn.MSS_V6.val = 1220 := by rw [conn.MSS_V6_eq]; rfl

theorem conn.DEFAULT_MSS_V4_eq : conn.DEFAULT_MSS_V4 = 536#u64 := by unfold conn.DEFAULT_MSS_V4; rfl

theorem conn.DEFAULT_MSS_V4_val : conn.DEFAULT_MSS_V4.val = 536 := by rw [conn.DEFAULT_MSS_V4_eq]; rfl

theorem conn.DEFAULT_MSS_V6_eq : conn.DEFAULT_MSS_V6 = 1220#u64 := by unfold conn.DEFAULT_MSS_V6; rfl

theorem conn.DEFAULT_MSS_V6_val : conn.DEFAULT_MSS_V6.val = 1220 := by rw [conn.DEFAULT_MSS_V6_eq]; rfl

theorem conn.R1_RETRANSMISSIONS_eq : conn.R1_RETRANSMISSIONS = 3#u8 := by unfold conn.R1_RETRANSMISSIONS; rfl

theorem conn.R1_RETRANSMISSIONS_val : conn.R1_RETRANSMISSIONS.val = 3 := by rw [conn.R1_RETRANSMISSIONS_eq]; rfl

/-- R2 for a SYN, as the layer counts it. -/
def conn.r2SynMs : U64 := 180001#u64

theorem conn.r2SynMs_val : conn.r2SynMs.val = 180001 := rfl

theorem conn.r2SynMs_lt_far : conn.r2SynMs.val < seq.FAR.val := by rw [conn.r2SynMs_val, seq.FAR_val]; decide

theorem conn.MIN_R2_SYN_MS_eq : conn.MIN_R2_SYN_MS = conn.r2SynMs := by unfold conn.MIN_R2_SYN_MS; rfl

theorem conn.MIN_R2_SYN_MS_val : conn.MIN_R2_SYN_MS.val = conn.r2SynMs.val := by rw [conn.MIN_R2_SYN_MS_eq]

theorem conn.MSL_MS_eq : conn.MSL_MS = 120000#u64 := by unfold conn.MSL_MS; rfl

theorem conn.MSL_MS_val : conn.MSL_MS.val = 120000 := by rw [conn.MSL_MS_eq]; rfl

theorem conn.DEFAULT_CHALLENGE_LIMIT_eq : conn.DEFAULT_CHALLENGE_LIMIT = 100#u32 := by unfold conn.DEFAULT_CHALLENGE_LIMIT; rfl

theorem conn.DEFAULT_CHALLENGE_LIMIT_val : conn.DEFAULT_CHALLENGE_LIMIT.val = 100 := by rw [conn.DEFAULT_CHALLENGE_LIMIT_eq]; rfl

theorem conn.TCP_FIN_TIMEOUT_MS_eq : conn.TCP_FIN_TIMEOUT_MS = 60000#u64 := by
  unfold conn.TCP_FIN_TIMEOUT_MS; rfl

theorem conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq : conn.DEFAULT_CHALLENGE_INTERVAL_MS = 1000#u64 := by unfold conn.DEFAULT_CHALLENGE_INTERVAL_MS; rfl

theorem conn.DEFAULT_CHALLENGE_INTERVAL_MS_val : conn.DEFAULT_CHALLENGE_INTERVAL_MS.val = 1000 := by rw [conn.DEFAULT_CHALLENGE_INTERVAL_MS_eq]; rfl

theorem conn.DEFAULT_R2_MS_eq : conn.DEFAULT_R2_MS = 180001#u64 := by unfold conn.DEFAULT_R2_MS; rfl

theorem conn.DEFAULT_R2_MS_val : conn.DEFAULT_R2_MS.val = 180001 := by rw [conn.DEFAULT_R2_MS_eq]; rfl

theorem conn.TCP_KEEPALIVE_INTVL_MS_eq : conn.TCP_KEEPALIVE_INTVL_MS = 75000#u64 := by
  unfold conn.TCP_KEEPALIVE_INTVL_MS; rfl

theorem conn.TCP_KEEPALIVE_INTVL_MS_val : conn.TCP_KEEPALIVE_INTVL_MS.val = 75000 := by
  rw [conn.TCP_KEEPALIVE_INTVL_MS_eq]; rfl

theorem conn.TCP_KEEPALIVE_PROBES_eq : conn.TCP_KEEPALIVE_PROBES = 9#u8 := by
  unfold conn.TCP_KEEPALIVE_PROBES; rfl

theorem conn.TCP_KEEPALIVE_PROBES_val : conn.TCP_KEEPALIVE_PROBES.val = 9 := by
  rw [conn.TCP_KEEPALIVE_PROBES_eq]; rfl

theorem conn.INVALID_RATELIMIT_MS_eq : conn.INVALID_RATELIMIT_MS = 500#u64 := by
  unfold conn.INVALID_RATELIMIT_MS; rfl

theorem conn.INVALID_RATELIMIT_MS_val : conn.INVALID_RATELIMIT_MS.val = 500 := by
  rw [conn.INVALID_RATELIMIT_MS_eq]; rfl

end fictionet_layer_tcp
