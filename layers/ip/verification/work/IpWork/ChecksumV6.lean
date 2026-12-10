import FictionetProtoIpCounted.icmp_quads
import FictionetLayerIpCounted.v6_message_of
import CodecWork.Blocks
import CodecWork.Sums

/-! # Work of composed byte folds -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_codec.Counted.checksum.total_le
counted_work fictionet_codec.Counted.checksum.Internet.take
counted_work fictionet_codec.Counted.checksum.Internet.take_long
counted_work fictionet_codec.Counted.checksum.Internet.Insts.Fictionet_codecParseBytewise.run
counted_work fictionet_proto_ip.Counted.icmp.checksum6
counted_work fictionet_layer_ip.Counted.v6.message_of
