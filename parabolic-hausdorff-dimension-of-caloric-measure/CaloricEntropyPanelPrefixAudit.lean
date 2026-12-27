module

public import Caloric.ActualEntropyProxy
public import Caloric.ActualEntropyElementary
public import Caloric.ActualEntropyCertificate
public import Caloric.ActualEntropyAggregate
public import Caloric.ActualEntropyBlockProbe
public import Caloric.ActualEntropyBlockProbe16
public import Caloric.ActualEntropyCertificateConst
public import Caloric.ActualEntropyChunk00
public import Caloric.ActualEntropyChunk01
public import Caloric.ActualEntropyChunk02
public import Caloric.ActualEntropyChunk03

@[expose] public section


-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPower_rpow
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPower_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPower_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairS_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairS_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairS_lo_le_hi
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_eq_inv_sqrt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairEta_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairCap_ge_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLo_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLo_le_hi
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLo_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairHi_antitone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDrift_monotone
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPsi_convex
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairProxy_panel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.exteriorJ_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairS_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairPsi_continuous
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairLo_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairHi_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairProxy_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDrift_continuousOn
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairProxy_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.pairDrift_integrable
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_proxy_panel_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_drift_panel_integral
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certQ_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certDown_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.le_certUp
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPiLo_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPiLo_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPiHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPiHi_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certSqrtLo_nonneg
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certSqrtHi_pos
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certSqrtIndex_sq
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certSqrt_encloses
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanPoly_cast
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanPoly_hasDerivAt
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanPoly_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanSmall_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.arctan_reduce_one
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanUnit_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.atanCert_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.logUnit_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.logCert_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPairSLo_le
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPairSHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certEtaHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certCapHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certJ_bounds
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certEndpoint_encloses
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certPsiHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certDriftHi_ge
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cert_entropy_panel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cert_drift_panel
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certBlock_endpoint
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.certBlock_step
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_entropy_block
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_drift_block
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_cert_block_final
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.actual_blocks_join
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_const_OK
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_block_0
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_probe_16
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_const_OK
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_0
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_16
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_32
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_32
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_48
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_48
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_64
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_64
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_80
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_80
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_96
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_96
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_112
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_112
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_128
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_chunk_0
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_128
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_144
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_160
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_160
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_176
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_176
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_192
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_192
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_208
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_208
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_224
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_224
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_240
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_240
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_256
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_chunk_1
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_256
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_272
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_288
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_288
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_304
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_304
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_320
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_320
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_336
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_336
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_352
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_352
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_368
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_368
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_384
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_chunk_2
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_384
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_400
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_416
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_416
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_432
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_432
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_448
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_448
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_464
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_464
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_480
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_480
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_496
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_block_496
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_until_512
-- Audited in full-environment final replay (scripts/auxiliary.json): #print axioms Caloric.Actual.entropy_full_chunk_3
